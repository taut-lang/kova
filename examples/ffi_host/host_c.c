#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "kova.h"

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

    printf("C host PASS: abi=%lld, pack_rules=%lld, proved=%lld, jit(17,25)=%lld, obj=%lldB, exe=%lldB, rv64_smoke=%lldB\n",
           (long long)ver, (long long)pack_rules, (long long)proved, (long long)jit_res,
           (long long)obj_sz, (long long)exe_sz, (long long)rv64_smoke);
    return 0;
}
