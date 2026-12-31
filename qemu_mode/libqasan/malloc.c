/*******************************************************************************
Copyright (c) 2019-2020, Andrea Fioraldi

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are met:

1. Redistributions of source code must retain the above copyright notice,
   this list of conditions and the following disclaimer.
2. Redistributions in binary form must reproduce the above copyright notice,
   this list of conditions and the following disclaimer in the documentation
   and/or other materials provided with the distribution.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND
ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED
WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE
FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
*******************************************************************************/

#include "libqasan.h"
#include <features.h>
#include <errno.h>
#include <stddef.h>
#include <pthread.h>

#define REDZONE_SIZE 128
#ifndef QUARANTINE_MAX_BYTES
#define QUARANTINE_MAX_BYTES 52428800
#endif

#if __STDC_VERSION__ < 201112L || \
    (defined(__FreeBSD__) && __FreeBSD_version < 1200000)
typedef struct {
  long long __ll;
  long double __ld;
} max_align_t;
#endif

#define ALLOC_ALIGN_SIZE (_Alignof(max_align_t))

struct chunk_begin {
  size_t requested_size;
  /* Actual backend usable bytes, including our metadata and alignment slack.
     Backend-private headers and allocator-wide retained arenas are not included. */
  size_t backing_size;
  void *aligned_orig;
  struct chunk_begin *next;
  struct chunk_begin *prev;
  _Alignas(max_align_t) char redzone[REDZONE_SIZE];
};

struct chunk_struct {
  struct chunk_begin begin;
  char redzone[REDZONE_SIZE];
};

#ifdef __GLIBC__
void *(*__lq_libc_malloc)(size_t);
void (*__lq_libc_free)(void *);
static size_t (*__lq_libc_malloc_usable_size)(void *);
#define backend_malloc __lq_libc_malloc
#define backend_free __lq_libc_free
#define backend_usable_size __lq_libc_malloc_usable_size

#define TMP_ZONE_SIZE 4096
static size_t __tmp_alloc_zone_idx;
static _Alignas(max_align_t) unsigned char __tmp_alloc_zone[TMP_ZONE_SIZE];
static int malloc_initializing;
#else
void *dlmalloc(size_t);
void dlfree(void *);
size_t dlmalloc_usable_size(void *);
#define backend_malloc dlmalloc
#define backend_free dlfree
#define backend_usable_size dlmalloc_usable_size
#endif

int __libqasan_malloc_initialized;
static struct chunk_begin *quarantine_top; /* newest */
static struct chunk_begin *quarantine_end; /* oldest */
static size_t quarantine_bytes;

#ifdef __BIONIC__
static pthread_mutex_t quarantine_lock;
#define LOCK_TRY pthread_mutex_trylock
#define LOCK_INIT pthread_mutex_init
#define LOCK_UNLOCK pthread_mutex_unlock
#else
static pthread_spinlock_t quarantine_lock;
#define LOCK_TRY pthread_spin_trylock
#define LOCK_INIT pthread_spin_init
#define LOCK_UNLOCK pthread_spin_unlock
#endif

/* Caller disables automatic QASAN checks. A failed try-lock leaves the FIFO
   untouched and the caller releases the incoming backing allocation directly. */
static int quarantine_push(struct chunk_begin *ck) {
  size_t bytes = ck->backing_size;
  if (bytes > QUARANTINE_MAX_BYTES) return 0;
  if (LOCK_TRY(&quarantine_lock)) return 0;

  while (quarantine_bytes > QUARANTINE_MAX_BYTES - bytes) {
    struct chunk_begin *oldest = quarantine_end;
    quarantine_end = oldest->prev;
    if (quarantine_end)
      quarantine_end->next = NULL;
    else
      quarantine_top = NULL;
    quarantine_bytes -= oldest->backing_size;
    backend_free(oldest->aligned_orig ? oldest->aligned_orig : oldest);
  }

  ck->prev = NULL;
  ck->next = quarantine_top;
  if (quarantine_top)
    quarantine_top->prev = ck;
  else
    quarantine_end = ck;
  quarantine_top = ck;
  quarantine_bytes += bytes;
  LOCK_UNLOCK(&quarantine_lock);
  return 1;
}

void __libqasan_init_malloc(void) {
  if (__libqasan_malloc_initialized) return;
#ifdef __GLIBC__
  if (malloc_initializing) return;
  malloc_initializing = 1;
  __lq_libc_malloc = ASSERT_DLSYM(malloc);
  __lq_libc_free = ASSERT_DLSYM(free);
  __lq_libc_malloc_usable_size = ASSERT_DLSYM(malloc_usable_size);
#endif
  LOCK_INIT(&quarantine_lock, PTHREAD_PROCESS_PRIVATE);
  __libqasan_malloc_initialized = 1;
#ifdef __GLIBC__
  malloc_initializing = 0;
#endif
  QASAN_LOG("Allocator initialization done.\n");
}

static int allocation_size(size_t size, size_t slack, size_t *total) {
  /* The rounded payload is exactly the extent representable as freed shadow.
     There is always a complete right redzone after that extent. */
  if (size > SIZE_MAX - (ALLOC_ALIGN_SIZE - 1)) goto overflow;
  size_t rounded = (size + ALLOC_ALIGN_SIZE - 1) & ~(ALLOC_ALIGN_SIZE - 1);
  if (rounded > SIZE_MAX - sizeof(struct chunk_struct) ||
      slack > SIZE_MAX - sizeof(struct chunk_struct) - rounded)
    goto overflow;
  *total = sizeof(struct chunk_struct) + rounded + slack;
  /* Linux allocation interfaces reject objects larger than PTRDIFF_MAX. */
  if (*total > PTRDIFF_MAX) goto overflow;
  return 1;
overflow:
  errno = ENOMEM;
  return 0;
}

#ifdef __GLIBC__
static int bootstrap_pointer(const void *ptr) {
  return (uintptr_t)ptr >= (uintptr_t)__tmp_alloc_zone &&
         (uintptr_t)ptr < (uintptr_t)__tmp_alloc_zone + TMP_ZONE_SIZE;
}

static void *bootstrap_alloc(size_t size, int zero) {
  size_t total;
  if (!allocation_size(size, 0, &total) ||
      total > TMP_ZONE_SIZE - __tmp_alloc_zone_idx) {
    errno = ENOMEM;
    return NULL;
  }
  struct chunk_begin *p = (void *)(__tmp_alloc_zone + __tmp_alloc_zone_idx);
  __tmp_alloc_zone_idx += total;
  p->requested_size = size;
  p->backing_size = total;
  p->aligned_orig = NULL;
  p->next = p->prev = NULL;
  __libqasan_memset(p + 1, zero ? 0 : 0xff, size);
  return p + 1;
}
#endif

size_t __libqasan_malloc_usable_size(void *ptr) {
  if (!ptr) return 0;
  struct chunk_begin *p = (struct chunk_begin *)ptr - 1;
  QASAN_LOAD(p, offsetof(struct chunk_begin, redzone));
  return p->requested_size;
}

/* Keep QASAN_ALLOC in each exported allocation wrapper: stripped-library frame
   attribution must continue naming the actual wrapper, not a static helper. */
void *__libqasan_malloc(size_t size) {
  size_t total;
  if (!allocation_size(size, 0, &total)) return NULL;
  if (!__libqasan_malloc_initialized) __libqasan_init_malloc();
#ifdef __GLIBC__
  if (!__libqasan_malloc_initialized) return bootstrap_alloc(size, 0);
#endif
  int state = QASAN_SWAP(QASAN_DISABLED);
  struct chunk_begin *p = backend_malloc(total);
  size_t backing = p ? backend_usable_size(p) : 0;
  QASAN_SWAP(state);
  if (!p) return NULL;

  QASAN_UNPOISON(p, backing);
  p->requested_size = size;
  p->backing_size = backing;
  p->aligned_orig = NULL;
  p->next = p->prev = NULL;
  QASAN_ALLOC(p + 1, (char *)(p + 1) + size);
  QASAN_POISON(p->redzone, REDZONE_SIZE, ASAN_HEAP_LEFT_RZ);
  size_t tail = ((size + ALLOC_ALIGN_SIZE - 1) & ~(ALLOC_ALIGN_SIZE - 1)) - size;
  QASAN_POISON((char *)(p + 1) + size, tail + REDZONE_SIZE, ASAN_HEAP_RIGHT_RZ);
  __libqasan_memset(p + 1, 0xff, size);
  return p + 1;
}

void __libqasan_free(void *ptr) {
  if (!ptr) return;
  int saved_errno = errno;
#ifdef __GLIBC__
  if (bootstrap_pointer(ptr)) return;
#endif
  struct chunk_begin *p = (struct chunk_begin *)ptr - 1;
  QASAN_LOAD(p, offsetof(struct chunk_begin, redzone));
  size_t size = p->requested_size;
  QASAN_STORE(ptr, size);
  /* Validate the base and record the free before backing memory can be reused.
     The dispatcher also rejects repeated zero-size deallocations. */
  QASAN_DEALLOC(ptr);
  QASAN_POISON(ptr, (size + ALLOC_ALIGN_SIZE - 1) & ~(size_t)(ALLOC_ALIGN_SIZE - 1),
               ASAN_HEAP_FREED);
  int state = QASAN_SWAP(QASAN_DISABLED);
  if (!quarantine_push(p))
    backend_free(p->aligned_orig ? p->aligned_orig : p);
  QASAN_SWAP(state);
  errno = saved_errno;
}

void *__libqasan_calloc(size_t nmemb, size_t size) {
  if (size && nmemb > SIZE_MAX / size) {
    errno = ENOMEM;
    return NULL;
  }
  size *= nmemb;
  size_t total;
  if (!allocation_size(size, 0, &total)) return NULL;
  if (!__libqasan_malloc_initialized) __libqasan_init_malloc();
#ifdef __GLIBC__
  /* dlsym can call calloc while resolving the backend itself. */
  if (!__libqasan_malloc_initialized) return bootstrap_alloc(size, 1);
#endif
  int state = QASAN_SWAP(QASAN_DISABLED);
  struct chunk_begin *p = backend_malloc(total);
  size_t backing = p ? backend_usable_size(p) : 0;
  QASAN_SWAP(state);
  if (!p) return NULL;

  QASAN_UNPOISON(p, backing);
  p->requested_size = size;
  p->backing_size = backing;
  p->aligned_orig = NULL;
  p->next = p->prev = NULL;
  QASAN_ALLOC(p + 1, (char *)(p + 1) + size);
  QASAN_POISON(p->redzone, REDZONE_SIZE, ASAN_HEAP_LEFT_RZ);
  size_t tail = ((size + ALLOC_ALIGN_SIZE - 1) & ~(ALLOC_ALIGN_SIZE - 1)) - size;
  QASAN_POISON((char *)(p + 1) + size, tail + REDZONE_SIZE, ASAN_HEAP_RIGHT_RZ);
  __libqasan_memset(p + 1, 0, size);
  return p + 1;
}

void *__libqasan_realloc(void *ptr, size_t size) {
  if (!ptr) return __libqasan_malloc(size);
  /* Match the supported Linux/glibc free-and-NULL realloc(p, 0) contract. */
  if (!size) {
    __libqasan_free(ptr);
    return NULL;
  }
  size_t n = __libqasan_malloc_usable_size(ptr);
  if (n > size) n = size;
  QASAN_LOAD(ptr, n);
  void *p = __libqasan_malloc(size);
  if (!p) return NULL; /* The old allocation remains owned by the caller. */
  __libqasan_memcpy(p, ptr, n);
  __libqasan_free(ptr);
  return p;
}

int __libqasan_posix_memalign(void **ptr, size_t align, size_t len) {
  if (!align || (align & (align - 1)) || align % sizeof(void *)) return EINVAL;
  size_t total;
  int saved_errno = errno;
  /* Even small requested alignments must leave our metadata naturally aligned. */
  size_t effective = align < ALLOC_ALIGN_SIZE ? ALLOC_ALIGN_SIZE : align;
  if (!allocation_size(len, effective - 1, &total)) {
    errno = saved_errno;
    return ENOMEM;
  }
  if (!__libqasan_malloc_initialized) __libqasan_init_malloc();
  int state = QASAN_SWAP(QASAN_DISABLED);
  char *orig = backend_malloc(total);
  size_t backing = orig ? backend_usable_size(orig) : 0;
  QASAN_SWAP(state);
  errno = saved_errno; /* posix_memalign reports errors in its return value. */
  if (!orig) return ENOMEM;

  QASAN_UNPOISON(orig, backing);
  uintptr_t start = (uintptr_t)orig + sizeof(struct chunk_begin);
  char *data = (char *)((start + effective - 1) & ~(uintptr_t)(effective - 1));
  struct chunk_begin *p = (struct chunk_begin *)data - 1;
  p->requested_size = len;
  p->backing_size = backing;
  p->aligned_orig = orig;
  p->next = p->prev = NULL;
  QASAN_ALLOC(data, data + len);
  QASAN_POISON(p->redzone, REDZONE_SIZE, ASAN_HEAP_LEFT_RZ);
  size_t tail = ((len + ALLOC_ALIGN_SIZE - 1) & ~(ALLOC_ALIGN_SIZE - 1)) - len;
  QASAN_POISON(data + len, tail + REDZONE_SIZE, ASAN_HEAP_RIGHT_RZ);
  __libqasan_memset(data, 0xff, len);
  *ptr = data;
  return 0;
}

void *__libqasan_memalign(size_t align, size_t len) {
  if (!align || (align & (align - 1))) {
    errno = EINVAL;
    return NULL;
  }
  void *ret;
  int error = __libqasan_posix_memalign(&ret,
      align < sizeof(void *) ? sizeof(void *) : align, len);
  if (error) {
    errno = error;
    return NULL;
  }
  return ret;
}

void *__libqasan_aligned_alloc(size_t align, size_t len) {
  if (!align || (align & (align - 1)) || len % align) {
    errno = EINVAL;
    return NULL;
  }
  return __libqasan_memalign(align, len);
}
