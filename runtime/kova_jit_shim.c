// runtime/kova_jit_shim.c — Pure ISO C Indirect Function-Pointer Trampoline (32 LOC, 0 OS headers, thread-safe TLS)
// All OS executable-memory PAL (MAP_JIT / mprotect / VirtualAlloc) lives in pure Taut `backend/pipeline/jit_pal.taut`.
#include <stdint.h>

typedef struct {
    int64_t r0;
    int64_t r1;
} kova_pair_i64_t;

#if defined(_MSC_VER)
static __declspec(thread) int64_t tls_kova_last_ret1 = 0;
#else
static _Thread_local int64_t tls_kova_last_ret1 = 0;
#endif

int64_t kova_jit_call0(int64_t fn_ptr) {
    return ((int64_t (*)(void))(uintptr_t)fn_ptr)();
}

int64_t kova_jit_call1(int64_t fn_ptr, int64_t a0) {
    return ((int64_t (*)(int64_t))(uintptr_t)fn_ptr)(a0);
}

int64_t kova_jit_call2(int64_t fn_ptr, int64_t a0, int64_t a1) {
    return ((int64_t (*)(int64_t, int64_t))(uintptr_t)fn_ptr)(a0, a1);
}

int64_t kova_jit_call3(int64_t fn_ptr, int64_t a0, int64_t a1, int64_t a2) {
    return ((int64_t (*)(int64_t, int64_t, int64_t))(uintptr_t)fn_ptr)(a0, a1, a2);
}

// AAPCS64 returns 16-byte struct `{i64, i64}` in `(x0, x1)` -> thread-safe via TLS!
int64_t kova_jit_call2_pair(int64_t fn_ptr, int64_t a0, int64_t a1) {
    kova_pair_i64_t p = ((kova_pair_i64_t (*)(int64_t, int64_t))(uintptr_t)fn_ptr)(a0, a1);
    tls_kova_last_ret1 = p.r1;
    return p.r0;
}

int64_t kova_jit_last_ret1(void) {
    return tls_kova_last_ret1;
}
