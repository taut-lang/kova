// runtime/kova_jit_shim.c — Minimal Cross-Platform JIT Executable Memory & Multi-Ret Trampoline (~90 LOC)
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

typedef struct {
    int64_t r0;
    int64_t r1;
} kova_pair_i64_t;

static int64_t g_kova_last_ret1 = 0;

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
    pthread_jit_write_protect_np(0);
#elif !defined(__APPLE__) && !defined(_WIN32)
    if (ptr != 0 && size > 0) mprotect((void *)(uintptr_t)ptr, (size_t)size, PROT_READ | PROT_WRITE);
#endif
}

void kova_jit_write_bytes(int64_t dst_ptr, const uint8_t *src, int64_t byte_len) {
    if (dst_ptr == 0 || src == NULL || byte_len <= 0) return;
    memcpy((uint8_t *)(uintptr_t)dst_ptr, src, (size_t)byte_len);
}

void kova_jit_write_end(int64_t ptr, int64_t size) {
    if (ptr == 0 || size <= 0) return;
#if defined(__APPLE__) && defined(__aarch64__)
    pthread_jit_write_protect_np(1);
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

int64_t kova_jit_call0(int64_t fn_ptr) {
    typedef int64_t (*f_t)(void);
    return ((f_t)(uintptr_t)fn_ptr)();
}

int64_t kova_jit_call1(int64_t fn_ptr, int64_t a0) {
    typedef int64_t (*f_t)(int64_t);
    return ((f_t)(uintptr_t)fn_ptr)(a0);
}

int64_t kova_jit_call2(int64_t fn_ptr, int64_t a0, int64_t a1) {
    typedef int64_t (*f_t)(int64_t, int64_t);
    return ((f_t)(uintptr_t)fn_ptr)(a0, a1);
}

int64_t kova_jit_call3(int64_t fn_ptr, int64_t a0, int64_t a1, int64_t a2) {
    typedef int64_t (*f_t)(int64_t, int64_t, int64_t);
    return ((f_t)(uintptr_t)fn_ptr)(a0, a1, a2);
}

// AAPCS64 returns 16-byte struct `{i64, i64}` in `(x0, x1)` -> natively captures 2-value KIR returns!
int64_t kova_jit_call2_pair(int64_t fn_ptr, int64_t a0, int64_t a1) {
    typedef kova_pair_i64_t (*f_t)(int64_t, int64_t);
    kova_pair_i64_t p = ((f_t)(uintptr_t)fn_ptr)(a0, a1);
    g_kova_last_ret1 = p.r1;
    return p.r0;
}

int64_t kova_jit_last_ret1(void) {
    return g_kova_last_ret1;
}

void kova_jit_free(int64_t ptr, int64_t size) {
    if (ptr == 0 || size <= 0) return;
#if defined(_WIN32)
    VirtualFree((void *)(uintptr_t)ptr, 0, MEM_RELEASE);
#else
    munmap((void *)(uintptr_t)ptr, (size_t)size);
#endif
}
