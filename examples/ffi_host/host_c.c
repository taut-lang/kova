#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include "kova.h"

static uint64_t current_maxrss_bytes(void) {
    struct rusage ru;
    if (getrusage(RUSAGE_SELF, &ru) != 0) return 0;
#ifdef __APPLE__
    return (uint64_t)ru.ru_maxrss;
#else
    return (uint64_t)ru.ru_maxrss * 1024ULL;
#endif
}

static char* build_multi_fn_kir(int n_funcs) {
    size_t cap = (size_t)n_funcs * 1024 + 256;
    char* buf = (char*)malloc(cap);
    assert(buf != NULL);
    size_t off = (size_t)snprintf(buf, cap, "module \"rss_unit\"\n");
    for (int i = 0; i < n_funcs; i++) {
        off += (size_t)snprintf(
            buf + off, cap - off,
            "fn @u_%d(i64, i64) -> (i64) cc(c) {\n"
            "entry(i64 %%n, i64 %%k):\n"
            "  %%s = stack_slot.ptr<as0> 16, align 8\n"
            "  %%c0 = const.i64 %d\n"
            "  %%c1 = const.i64 1\n"
            "  store %%s, %%c0, align 8\n"
            "  jmp lp(%%c0, %%k)\n"
            "lp(i64 %%i, i64 %%acc):\n"
            "  %%v = load.i64 %%s, align 8\n"
            "  %%t = add.wrap.i64 %%acc, %%v\n"
            "  %%t2 = xor.i64 %%t, %%i\n"
            "  store %%s, %%t2, align 8\n"
            "  %%i2 = add.wrap.i64 %%i, %%c1\n"
            "  %%go = icmp.slt %%i2, %%n\n"
            "  br %%go, lp(%%i2, %%t2), done(%%t2)\n"
            "done(i64 %%r):\n"
            "  ret %%r\n"
            "}\n",
            i, i + 1
        );
    }
    return buf;
}

static const char* KIR_MIX =
    "module \"c_host_demo\"\n"
    "fn @mix(i64, i64) -> (i64) cc(c) {\n"
    "bb0(i64 %a, i64 %b):\n"
    "  %three = const.i64 3\n"
    "  %p = mul.wrap.i64 %a, %three\n"
    "  %r = add.wrap.i64 %p, %b\n"
    "  ret %r\n"
    "}\n";

static const char* KIR_EXE =
    "module \"c_host_exe\"\n"
    "fn @main() -> (i64) cc(c) {\n"
    "bb0():\n"
    "  %a = const.i64 40\n"
    "  %b = const.i64 2\n"
    "  %s = add.wrap.i64 %a, %b\n"
    "  ret %s\n"
    "}\n";

int main(int argc, char** argv) {
    const char* out_obj = (argc > 1) ? argv[1] : "/tmp/libkova_c_test.o";
    const char* out_exe = (argc > 2) ? argv[2] : "/tmp/libkova_c_test_bin";

    int64_t ver = kova_abi_version();
    assert(ver == 700);

    int64_t pack_rules = kova_verify_all_target_packs();
    assert(pack_rules >= 100);

    int64_t proved = kova_verify_rules_count();
    assert(proved >= 14);

    assert(kova_verify_kir_cstr((const uint8_t*)KIR_MIX) == 1);
    assert(kova_verify_kir_cstr((const uint8_t*)"broken kir") < 0);

    int64_t jit_res = kova_jit_eval_2_i64((const uint8_t*)KIR_MIX, (const uint8_t*)"mix", 17, 25);
    assert(jit_res == 76);

    int64_t obj_sz = kova_compile_kir_file((const uint8_t*)KIR_MIX, 8, 2, (const uint8_t*)out_obj);
    assert(obj_sz > 512);

    int64_t exe_sz = kova_build_exe_file((const uint8_t*)KIR_EXE, 1, 2, (const uint8_t*)"main", (const uint8_t*)out_exe);
    assert(exe_sz > 16384);

    int64_t rv64_smoke = kova_compile_smoke_code_bytes(9, 2);
    assert(rv64_smoke >= 8);

    // Multi-unit sequential in-process compilation: verify deterministic size & bounded steady-state RSS!
    char* multi_kir = build_multi_fn_kir(16);
    char rss_obj[512];
    snprintf(rss_obj, sizeof(rss_obj), "%s.rss.o", out_obj);
    int64_t first_sz = 0;
    uint64_t rss_mid = 0;
    uint64_t rss_end = 0;
    for (int iter = 0; iter < 24; iter++) {
        int64_t sz = kova_compile_kir_file((const uint8_t*)multi_kir, 1, 2, (const uint8_t*)rss_obj);
        assert(sz > 1024);
        if (iter == 0) first_sz = sz;
        assert(sz == first_sz);
        if (iter == 11) rss_mid = current_maxrss_bytes();
        if (iter == 23) rss_end = current_maxrss_bytes();
    }
    free(multi_kir);
    remove(rss_obj);
    uint64_t rss_delta = (rss_end > rss_mid) ? (rss_end - rss_mid) : 0;
    // Steady-state growth across 12 full 16-function -O2 compiles must stay strictly bounded (< 8 MiB)
    assert(rss_delta < 8ULL * 1024ULL * 1024ULL);

    printf("C host PASS: abi=%lld, pack_rules=%lld, proved=%lld, jit(17,25)=%lld, obj=%lldB, exe=%lldB, rv64_smoke=%lldB, multi24_rss_delta=%.2fMB\n",
           (long long)ver, (long long)pack_rules, (long long)proved, (long long)jit_res,
           (long long)obj_sz, (long long)exe_sz, (long long)rv64_smoke,
           (double)rss_delta / (1024.0 * 1024.0));
    return 0;
}
