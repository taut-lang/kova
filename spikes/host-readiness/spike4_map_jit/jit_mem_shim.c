// Minimal cross-platform JIT executable memory shim (~65 LOC) for Kova Tier-0 JIT
// Handles Apple Silicon W^X (`MAP_JIT` + `pthread_jit_write_protect_np` + `sys_icache_invalidate`),
// Linux `mmap`/`mprotect`, and Windows `VirtualAlloc`.

#include <stdint.h>
#include <stddef.h>
#include <string.h>

#if defined(__APPLE__)
#include <sys/mman.h>
#include <pthread.h>
#include <libkern/OSCacheControl.h>
#elif defined(_WIN32)
#include <windows.h>
#else
#include <sys/mman.h>
#endif

int64_t kova_jit_alloc(int64_t size) {
    if (size <= 0) return 0;
#if defined(__APPLE__)
    void *p = mmap(NULL, (size_t)size, PROT_READ | PROT_WRITE | PROT_EXEC,
                   MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
    return (p == MAP_FAILED) ? 0 : (int64_t)(uintptr_t)p;
#elif defined(_WIN32)
    void *p = VirtualAlloc(NULL, (SIZE_T)size, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);
    return (int64_t)(uintptr_t)p;
#else
    void *p = mmap(NULL, (size_t)size, PROT_READ | PROT_WRITE,
                   MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    return (p == MAP_FAILED) ? 0 : (int64_t)(uintptr_t)p;
#endif
}

void kova_jit_write_begin(int64_t ptr, int64_t size) {
    (void)ptr;
    (void)size;
#if defined(__APPLE__) && defined(__aarch64__)
    pthread_jit_write_protect_np(0); // Enable write, disable exec on this thread
#elif !defined(__APPLE__) && !defined(_WIN32)
    if (ptr != 0 && size > 0) mprotect((void *)(uintptr_t)ptr, (size_t)size, PROT_READ | PROT_WRITE);
#endif
}

void kova_jit_write_bytes(int64_t dst_ptr, const uint8_t *src, int64_t byte_len) {
    if (dst_ptr == 0 || src == NULL || byte_len <= 0) return;
    memcpy((uint8_t *)(uintptr_t)dst_ptr, src, (size_t)byte_len);
}

void kova_jit_write_u32(int64_t ptr, int64_t byte_offset, int64_t word) {
    if (ptr == 0 || byte_offset < 0) return;
    uint32_t v = (uint32_t)word;
    memcpy((uint8_t *)(uintptr_t)ptr + (size_t)byte_offset, &v, sizeof(v));
}

void kova_jit_write_end(int64_t ptr, int64_t size) {
    if (ptr == 0 || size <= 0) return;
#if defined(__APPLE__) && defined(__aarch64__)
    pthread_jit_write_protect_np(1); // Re-enable exec, disable write (W^X)
    sys_icache_invalidate((void *)(uintptr_t)ptr, (size_t)size);
#elif defined(_WIN32)
    DWORD old_prot = 0;
    VirtualProtect((void *)(uintptr_t)ptr, (SIZE_T)size, PAGE_EXECUTE_READ, &old_prot);
    FlushInstructionCache(GetCurrentProcess(), (void *)(uintptr_t)ptr, (SIZE_T)size);
#else
    mprotect((void *)(uintptr_t)ptr, (size_t)size, PROT_READ | PROT_EXEC);
    __builtin___clear_cache((char *)(uintptr_t)ptr, (char *)(uintptr_t)ptr + (size_t)size);
#endif
}

int64_t kova_jit_call1(int64_t fn_ptr, int64_t a0) {
    typedef int64_t (*fn1_t)(int64_t);
    fn1_t f = (fn1_t)(uintptr_t)fn_ptr;
    return f(a0);
}

int64_t kova_jit_call2(int64_t fn_ptr, int64_t a0, int64_t a1) {
    typedef int64_t (*fn2_t)(int64_t, int64_t);
    fn2_t f = (fn2_t)(uintptr_t)fn_ptr;
    return f(a0, a1);
}

void kova_jit_free(int64_t ptr, int64_t size) {
    if (ptr == 0 || size <= 0) return;
#if defined(_WIN32)
    VirtualFree((void *)(uintptr_t)ptr, 0, MEM_RELEASE);
#else
    munmap((void *)(uintptr_t)ptr, (size_t)size);
#endif
}
