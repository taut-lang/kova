#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#ifdef __APPLE__
#include <libkern/OSCacheControl.h>
#endif
#ifndef _WIN32
#include <pthread.h>
#endif
#include "kova.h"

static uint32_t rd_u32_le(const uint8_t* p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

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

#ifndef _WIN32
typedef struct {
    int tid;
    const char* kir_src;
    size_t kir_len;
    const char* target;
    const uint8_t* expected_bytes;
    int64_t expected_len;
    int iters;
} reentrant_worker_args;

static void* reentrant_stress_worker(void* raw) {
    reentrant_worker_args* a = (reentrant_worker_args*)raw;
    for (int it = 0; it < a->iters; it++) {
        int64_t out_ptr = 0, out_len = 0, err_ptr = 111, err_len = 222;
        int64_t rc = kova_compile_kbc_mem_reentrant(
            (const uint8_t*)a->kir_src, (int64_t)a->kir_len,
            (const uint8_t*)a->target, 2,
            &out_ptr, &out_len, &err_ptr, &err_len
        );
        assert(rc == 0 && out_ptr != 0 && out_len == a->expected_len);
        assert(err_ptr == 0 && err_len == 0);
        const uint8_t* got = (const uint8_t*)(uintptr_t)out_ptr;
        assert(memcmp(got, a->expected_bytes, (size_t)out_len) == 0);
        kova_free_buf(got, out_len);

        // Interleave failing reentrant compile on every worker to prove lock-free error buffers!
        int64_t bad_ptr = 9, bad_len = 9, berr_ptr = 0, berr_len = 0;
        int64_t brc = kova_compile_kbc_mem_reentrant(
            (const uint8_t*)a->kir_src, (int64_t)a->kir_len,
            (const uint8_t*)"bogus-concurrent-target", 2,
            &bad_ptr, &bad_len, &berr_ptr, &berr_len
        );
        assert(brc == -10 && bad_ptr == 0 && bad_len == 0);
        assert(berr_ptr != 0 && berr_len > 10);
        const char* berr = (const char*)(uintptr_t)berr_ptr;
        assert(berr[berr_len] == '\0');
        assert(strstr(berr, "unsupported target") != NULL);
        kova_free_buf((const uint8_t*)berr, berr_len);
    }
    return NULL;
}
#endif

int main(int argc, char** argv) {
    const char* out_obj = (argc > 1) ? argv[1] : "/tmp/libkova_c_test.o";
    const char* out_exe = (argc > 2) ? argv[2] : "/tmp/libkova_c_test_bin";

    int64_t ver = kova_abi_version();
    assert(ver == 710);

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

    // Wave 4: Pure in-memory `kova_compile_kbc_buf` (zero disk I/O!) for macOS ARM64 (1) & Windows ARM64 (10)
    size_t mix_len = strlen(KIR_MIX);
    int64_t need_a64 = kova_compile_kbc_buf((const uint8_t*)KIR_MIX, (int64_t)mix_len, 1, 2, NULL, 0);
    assert(need_a64 > 256);
    uint8_t* a64_buf = (uint8_t*)malloc((size_t)need_a64);
    assert(a64_buf != NULL);
    int64_t got_a64 = kova_compile_kbc_buf((const uint8_t*)KIR_MIX, (int64_t)mix_len, 1, 2, a64_buf, need_a64);
    assert(got_a64 == need_a64);
    assert(rd_u32_le(a64_buf) == 0xfeedfacfU); // Mach-O 64-bit magic
    free(a64_buf);

    int64_t need_win_a64 = kova_compile_kbc_buf((const uint8_t*)KIR_MIX, (int64_t)mix_len, 10, 2, NULL, 0);
    assert(need_win_a64 >= 100);
    uint8_t* win_buf = (uint8_t*)malloc((size_t)need_win_a64);
    assert(win_buf != NULL);
    int64_t got_win_a64 = kova_compile_kbc_buf((const uint8_t*)KIR_MIX, (int64_t)mix_len, 10, 2, win_buf, need_win_a64);
    assert(got_win_a64 == need_win_a64);
    assert(win_buf[0] == 0x64 && win_buf[1] == 0xAA); // COFF IMAGE_FILE_MACHINE_ARM64 (0xAA64)
    free(win_buf);

    // Wave 5: target_id=11 (x86_64-macos Mach-O) & target_id=12 (arm32-thumb2 ELF32 EM_ARM=40)!
    int64_t need_x64_mac = kova_compile_kbc_buf((const uint8_t*)KIR_MIX, (int64_t)mix_len, 11, 2, NULL, 0);
    assert(need_x64_mac > 256);
    uint8_t* x64_mac_buf = (uint8_t*)malloc((size_t)need_x64_mac);
    assert(x64_mac_buf != NULL);
    int64_t got_x64_mac = kova_compile_kbc_buf((const uint8_t*)KIR_MIX, (int64_t)mix_len, 11, 2, x64_mac_buf, need_x64_mac);
    assert(got_x64_mac == need_x64_mac);
    assert(rd_u32_le(x64_mac_buf) == 0xfeedfacfU);      // Mach-O 64-bit magic
    assert(rd_u32_le(x64_mac_buf + 4) == 0x01000007U);  // CPU_TYPE_X86_64
    free(x64_mac_buf);

    int64_t need_arm32 = kova_compile_kbc_buf((const uint8_t*)KIR_MIX, (int64_t)mix_len, 12, 2, NULL, 0);
    assert(need_arm32 > 128);
    uint8_t* arm32_buf = (uint8_t*)malloc((size_t)need_arm32);
    assert(arm32_buf != NULL);
    int64_t got_arm32 = kova_compile_kbc_buf((const uint8_t*)KIR_MIX, (int64_t)mix_len, 12, 2, arm32_buf, need_arm32);
    assert(got_arm32 == need_arm32);
    assert(arm32_buf[0] == 0x7f && arm32_buf[1] == 'E' && arm32_buf[2] == 'L' && arm32_buf[3] == 'F');
    assert(arm32_buf[4] == 1);                          // ELFCLASS32
    assert((uint16_t)(arm32_buf[18] | (arm32_buf[19] << 8)) == 40U); // EM_ARM = 40
    free(arm32_buf);

    // Wave 4: Pure in-memory Tier-2 JIT `kova_jit_compile_kbc_buf` (`opt_level = 5` fast single-fn -O2)
    // Parses `KJIT` v1 metadata table, copies raw machine code into executable W^X memory, and calls it directly!
    uint8_t jit_code[4096];
    uint8_t jit_meta[4096];
    int64_t jit_code_len = kova_jit_compile_kbc_buf(
        (const uint8_t*)KIR_MIX, (int64_t)mix_len, 1, 5,
        jit_code, (int64_t)sizeof(jit_code),
        jit_meta, (int64_t)sizeof(jit_meta)
    );
    assert(jit_code_len > 0 && jit_code_len <= (int64_t)sizeof(jit_code));
    assert(rd_u32_le(jit_meta + 0) == 0x54494A4BU); // "KJIT"
    assert(rd_u32_le(jit_meta + 4) == 1U);          // version 1
    uint32_t kjit_nf = rd_u32_le(jit_meta + 8);
    uint32_t kjit_nr = rd_u32_le(jit_meta + 12);
    assert(kjit_nf == 1U && kjit_nr == 0U);
    uint32_t fn_name_off = rd_u32_le(jit_meta + 20);
    uint32_t fn_name_len = rd_u32_le(jit_meta + 24);
    uint32_t fn_code_off = rd_u32_le(jit_meta + 28);
    uint32_t fn_code_sz = rd_u32_le(jit_meta + 32);
    const char* fn_str = (const char*)(jit_meta + 20 + kjit_nf * 16 + kjit_nr * 24 + fn_name_off);
    assert(fn_name_len == 3U && memcmp(fn_str, "mix", 3) == 0);
    assert(fn_code_off + fn_code_sz <= (uint32_t)jit_code_len);
#if defined(__APPLE__) && defined(__aarch64__)
    void* jmem = mmap(NULL, 16384, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
    assert(jmem != MAP_FAILED);
    pthread_jit_write_protect_np(0);
    memcpy(jmem, jit_code, (size_t)jit_code_len);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(jmem, (size_t)jit_code_len);
    typedef int64_t (*MixFn)(int64_t, int64_t);
    MixFn mix_fn = (MixFn)((uint8_t*)jmem + fn_code_off);
    int64_t tier2_res = mix_fn(19, 100);
    assert(tier2_res == 157); // 19 * 3 + 100
    munmap(jmem, 16384);
#endif

    // Wave 8A: Zero-temp-file `kova_compile_kbc_mem` + `kova_free_buf` + `kova_last_error` (ABI 710)
    // Verify Mach-O ARM64, ELF64 x86_64, ELF64 AArch64 (`aarch64-linux` AAPCS64 varargs), COFF x64,
    // byte-for-byte parity with `kova_compile_file`, and zero leaked buffers!
    {
        int64_t mem_ptr = 0;
        int64_t mem_len = 0;
        int64_t rc = kova_compile_kbc_mem(
            (const uint8_t*)KIR_MIX, (int64_t)mix_len,
            (const uint8_t*)"aarch64-macos", 2, &mem_ptr, &mem_len
        );
        assert(rc == 0 && mem_ptr != 0 && mem_len > 256);
        const uint8_t* p_a64 = (const uint8_t*)(uintptr_t)mem_ptr;
        assert(rd_u32_le(p_a64) == 0xfeedfacfU);

        // Byte-for-byte parity against `kova_compile_file`!
        char tmp_kir[512];
        char tmp_obj[512];
        snprintf(tmp_kir, sizeof(tmp_kir), "%s.mem_parity.kir", out_obj);
        snprintf(tmp_obj, sizeof(tmp_obj), "%s.mem_parity.o", out_obj);
        FILE* fk = fopen(tmp_kir, "wb");
        assert(fk != NULL);
        assert(fwrite(KIR_MIX, 1, mix_len, fk) == mix_len);
        fclose(fk);
        int64_t file_sz = kova_compile_file((const uint8_t*)tmp_kir, 1, 2, (const uint8_t*)tmp_obj);
        assert(file_sz == mem_len);
        FILE* fo = fopen(tmp_obj, "rb");
        assert(fo != NULL);
        uint8_t* file_buf = (uint8_t*)malloc((size_t)file_sz);
        assert(file_buf != NULL);
        assert((int64_t)fread(file_buf, 1, (size_t)file_sz, fo) == file_sz);
        fclose(fo);
        assert(memcmp(p_a64, file_buf, (size_t)mem_len) == 0);
        free(file_buf);
        remove(tmp_kir);
        remove(tmp_obj);
        kova_free_buf(p_a64, mem_len);
        kova_free_buf(NULL, 0);

        // x86_64-linux ELF64 (EM_X86_64 = 62)
        mem_ptr = 0; mem_len = 0;
        rc = kova_compile_kbc_mem(
            (const uint8_t*)KIR_MIX, (int64_t)mix_len,
            (const uint8_t*)"x86_64-linux", 2, &mem_ptr, &mem_len
        );
        assert(rc == 0 && mem_ptr != 0 && mem_len > 256);
        const uint8_t* p_x64 = (const uint8_t*)(uintptr_t)mem_ptr;
        assert(p_x64[0] == 0x7f && p_x64[1] == 'E' && p_x64[2] == 'L' && p_x64[3] == 'F');
        assert((uint16_t)(p_x64[18] | (p_x64[19] << 8)) == 62U);
        kova_free_buf(p_x64, mem_len);

        // aarch64-linux ELF64 (EM_AARCH64 = 183) with variadic call (Linux AAPCS64 register varargs!)
        const char* kir_vararg =
            "module \"va_linux\"\n"
            "extern fn @c_vfn(ptr<as0>, i64, ...) -> (i64) cc(c)\n"
            "fn @call_va(ptr<as0>, i64, i64) -> (i64) cc(c) {\n"
            "entry(ptr<as0> %p, i64 %n, i64 %v):\n"
            "  %r = call.i64 @c_vfn(%p, %n, %v)\n"
            "  ret %r\n"
            "}\n";
        mem_ptr = 0; mem_len = 0;
        rc = kova_compile_kbc_mem(
            (const uint8_t*)kir_vararg, (int64_t)strlen(kir_vararg),
            (const uint8_t*)"aarch64-linux", 2, &mem_ptr, &mem_len
        );
        assert(rc == 0 && mem_ptr != 0 && mem_len > 256);
        const uint8_t* p_a64l = (const uint8_t*)(uintptr_t)mem_ptr;
        assert(p_a64l[0] == 0x7f && p_a64l[1] == 'E' && p_a64l[2] == 'L' && p_a64l[3] == 'F');
        assert((uint16_t)(p_a64l[18] | (p_a64l[19] << 8)) == 183U);
        kova_free_buf(p_a64l, mem_len);

        // Error reporting via `kova_last_error()` + Wave 10 `kova_supports_target()` non-mutation check!
        mem_ptr = 123; mem_len = 456;
        rc = kova_compile_kbc_mem(
            (const uint8_t*)KIR_MIX, (int64_t)mix_len,
            (const uint8_t*)"bogus-target", 2, &mem_ptr, &mem_len
        );
        assert(rc == -10 && mem_ptr == 0 && mem_len == 0);
        const char* err = (const char*)kova_last_error();
        assert(err != NULL && strstr(err, "unsupported target") != NULL);
        char saved_err[256];
        snprintf(saved_err, sizeof(saved_err), "%s", err);
        assert(kova_supports_target((const uint8_t*)"aarch64-macos") == 1);
        assert(kova_supports_target((const uint8_t*)"x86_64-linux") == 1);
        assert(kova_supports_target((const uint8_t*)"x86_64-windows") == 1);
        assert(kova_supports_target((const uint8_t*)"aarch64-windows") == 1);
        assert(kova_supports_target((const uint8_t*)"riscv64") == 1);
        assert(kova_supports_target((const uint8_t*)"wasm32") == 1);
        assert(kova_supports_target((const uint8_t*)"bogus-target") == 0);
        assert(kova_supports_target(NULL) == 0);
        const char* err_after = (const char*)kova_last_error();
        assert(err_after != NULL && strcmp(err_after, saved_err) == 0);

        // Wave 15A (K9): IR verification failure (`rc == -3`) must report a clean ASCII
        // diagnostic via `kova_last_error()` (never garbled pointer/struct bytes!).
        const char* kir_bad_verify =
            "module \"bad_k9\"\n"
            "fn @broken_k9_fn(i64) -> (i64) cc(c) {\n"
            "entry(i64 %x):\n"
            "  %c = const.i32 1\n"
            "  %r = add.wrap.i64 %x, %c\n"
            "  ret %r\n"
            "}\n";
        mem_ptr = 777; mem_len = 888;
        rc = kova_compile_kbc_mem(
            (const uint8_t*)kir_bad_verify, (int64_t)strlen(kir_bad_verify),
            (const uint8_t*)"aarch64-macos", 2, &mem_ptr, &mem_len
        );
        assert(rc == -3 && mem_ptr == 0 && mem_len == 0);
        const char* err_k9 = (const char*)kova_last_error();
        assert(err_k9 != NULL);
        size_t err_k9_len = strlen(err_k9);
        assert(err_k9_len > 16 && err_k9_len < 512);
        for (size_t ci = 0; ci < err_k9_len; ci++) {
            unsigned char ch = (unsigned char)err_k9[ci];
            assert(ch >= 0x20 && ch <= 0x7e);
        }
        assert(strstr(err_k9, "ir verify failed") != NULL);
        assert(strstr(err_k9, "broken_k9_fn") != NULL);

        // D-68: Pure in-process multi-dialect assembler `kova_assemble` (GAS / Intel / Plan 9 -> ELF64 / Mach-O 64)!
        const char* asm_a64 =
            ".text\n"
            ".globl add_asm\n"
            "add_asm:\n"
            "  add x0, x0, x1\n"
            "  ret\n";
        mem_ptr = 0; mem_len = 0;
        rc = kova_assemble(
            (const uint8_t*)asm_a64, (int64_t)strlen(asm_a64),
            (const uint8_t*)"gas", (const uint8_t*)"aarch64-macos",
            &mem_ptr, &mem_len
        );
        assert(rc == 0 && mem_ptr != 0 && mem_len > 128);
        const uint8_t* p_asm_mac = (const uint8_t*)(uintptr_t)mem_ptr;
        assert(rd_u32_le(p_asm_mac) == 0xfeedfacfU);
        kova_free_buf(p_asm_mac, mem_len);

        const char* asm_x64_intel =
            ".text\n"
            ".globl add_x64\n"
            "add_x64:\n"
            "  mov rax, rdi\n"
            "  add rax, rsi\n"
            "  ret\n";
        mem_ptr = 0; mem_len = 0;
        rc = kova_assemble(
            (const uint8_t*)asm_x64_intel, (int64_t)strlen(asm_x64_intel),
            (const uint8_t*)"intel", (const uint8_t*)"x86_64-linux",
            &mem_ptr, &mem_len
        );
        assert(rc == 0 && mem_ptr != 0 && mem_len > 128);
        const uint8_t* p_asm_elf = (const uint8_t*)(uintptr_t)mem_ptr;
        assert(p_asm_elf[0] == 0x7f && p_asm_elf[1] == 'E' && p_asm_elf[2] == 'L' && p_asm_elf[3] == 'F');
        assert((uint16_t)(p_asm_elf[18] | (p_asm_elf[19] << 8)) == 62U);
        kova_free_buf(p_asm_elf, mem_len);

        // Wave 22: Canonical hardware targets JSON discovery via C-ABI (`kova_targets_json`)
        int64_t tgt_ptr = 0, tgt_len = 0;
        // Negative controls: null slots & aliased `&slot, &slot` MUST fail closed BEFORE writes/allocations!
        assert(kova_targets_json(NULL, &tgt_len) == -1);
        assert(kova_targets_json(&tgt_ptr, NULL) == -1);
        int64_t alias_slot = 0x1234;
        assert(kova_targets_json(&alias_slot, &alias_slot) == -1 && alias_slot == 0x1234);
        assert(kova_last_error() != NULL && strstr((const char*)kova_last_error(), "aliased") != NULL);

        rc = kova_targets_json(&tgt_ptr, &tgt_len);
        assert(rc == 0 && tgt_ptr != 0 && tgt_len > 256);
        const char* tgt_json = (const char*)(uintptr_t)tgt_ptr;
        assert(tgt_json[tgt_len] == '\0');
        assert(strstr(tgt_json, "\"aarch64-macos\"") != NULL);
        assert(strstr(tgt_json, "\"x86_64-linux\"") != NULL);
        assert(strstr(tgt_json, "\"riscv64\"") != NULL);
        assert(strstr(tgt_json, "\"wasm32\"") != NULL);
        assert(strstr(tgt_json, "\"ktpk_contract_version\"") != NULL);
        kova_free_buf((const uint8_t*)tgt_json, tgt_len);

        // P1: Lock-free reentrant `kova_compile_kbc_mem_reentrant` (zero global mutation + 8-thread stress!)
        // Prime thread-local `kova_last_error()` first and verify reentrant calls NEVER mutate it!
        {
            int64_t p0 = 0, l0 = 0;
            assert(kova_compile_kbc_mem(
                (const uint8_t*)KIR_MIX, (int64_t)mix_len,
                (const uint8_t*)"sentinel-tls-target", 2, &p0, &l0
            ) == -10);
            const char* tls_before = (const char*)kova_last_error();
            assert(tls_before != NULL && strstr(tls_before, "sentinel-tls-target") != NULL);
            char saved_tls[256];
            snprintf(saved_tls, sizeof(saved_tls), "%s", tls_before);

            // Negative controls: aliased slots (rejected BEFORE writes/allocations!) & IR verify error (`rc == -3`)
            int64_t alias_re = 0x55;
            assert(kova_compile_kbc_mem_reentrant(
                (const uint8_t*)KIR_MIX, (int64_t)mix_len,
                (const uint8_t*)"aarch64-macos", 2, &alias_re, &alias_re, NULL, NULL
            ) == -1 && alias_re == 0x55);

            // R1 P1-2 regression: `out_ptr_slot == NULL` + aliased `out_err_ptr_slot == out_err_len_slot`
            // MUST fail closed with -1 without allocating/leaking an error buffer or corrupting the slot!
            int64_t alias_err = 0x77;
            int64_t null_len = 0x99;
            assert(kova_compile_kbc_mem_reentrant(
                (const uint8_t*)KIR_MIX, (int64_t)mix_len,
                (const uint8_t*)"aarch64-macos", 2, NULL, &null_len, &alias_err, &alias_err
            ) == -1 && alias_err == 0x77 && null_len == 0x99);

            // Non-aliased NULL output slot MUST cleanly report heap error buffer (freed via kova_free_buf)
            int64_t rp = 0, rl = 123, ep = 0, el = 0;
            assert(kova_compile_kbc_mem_reentrant(
                (const uint8_t*)KIR_MIX, (int64_t)mix_len,
                (const uint8_t*)"aarch64-macos", 2, NULL, &rl, &ep, &el
            ) == -1 && rl == 0 && ep != 0 && el > 10);
            const char* null_err = (const char*)(uintptr_t)ep;
            assert(null_err[el] == '\0' && strstr(null_err, "null output slot") != NULL);
            kova_free_buf((const uint8_t*)null_err, el);

            rp = 0; rl = 0; ep = 0; el = 0;
            int64_t bad_rc = kova_compile_kbc_mem_reentrant(
                (const uint8_t*)kir_bad_verify, (int64_t)strlen(kir_bad_verify),
                (const uint8_t*)"aarch64-macos", 2, &rp, &rl, &ep, &el
            );
            assert(bad_rc == -3 && rp == 0 && rl == 0 && ep != 0 && el > 16);
            const char* rerr = (const char*)(uintptr_t)ep;
            assert(rerr[el] == '\0' && strstr(rerr, "broken_k9_fn") != NULL);
            kova_free_buf((const uint8_t*)rerr, el);

            // Verify calling thread's `kova_last_error()` remained completely untouched!
            const char* tls_after = (const char*)kova_last_error();
            assert(tls_after != NULL && strcmp(tls_after, saved_tls) == 0);

#ifndef _WIN32
            // 8-thread concurrent lock-free stress test across 4 distinct targets
            const char* targets[4] = { "aarch64-macos", "x86_64-linux", "aarch64-linux", "riscv64" };
            char* stress_kir = build_multi_fn_kir(4);
            size_t stress_len = strlen(stress_kir);
            uint8_t* golden_buf[4];
            int64_t golden_len[4];
            for (int t = 0; t < 4; t++) {
                int64_t gp = 0, gl = 0, gep = 0, gel = 0;
                int64_t grc = kova_compile_kbc_mem_reentrant(
                    (const uint8_t*)stress_kir, (int64_t)stress_len,
                    (const uint8_t*)targets[t], 2, &gp, &gl, &gep, &gel
                );
                assert(grc == 0 && gp != 0 && gl > 256 && gep == 0 && gel == 0);
                golden_buf[t] = (uint8_t*)(uintptr_t)gp;
                golden_len[t] = gl;
            }
            pthread_t th[8];
            reentrant_worker_args args[8];
            for (int i = 0; i < 8; i++) {
                args[i].tid = i;
                args[i].kir_src = stress_kir;
                args[i].kir_len = stress_len;
                args[i].target = targets[i % 4];
                args[i].expected_bytes = golden_buf[i % 4];
                args[i].expected_len = golden_len[i % 4];
                args[i].iters = 4;
                assert(pthread_create(&th[i], NULL, reentrant_stress_worker, &args[i]) == 0);
            }
            for (int i = 0; i < 8; i++) {
                assert(pthread_join(th[i], NULL) == 0);
            }
            for (int t = 0; t < 4; t++) {
                kova_free_buf(golden_buf[t], golden_len[t]);
            }
            free(stress_kir);
            // Main thread `kova_last_error()` STILL untouched after 8-thread concurrent stress!
            const char* tls_post = (const char*)kova_last_error();
            assert(tls_post != NULL && strcmp(tls_post, saved_tls) == 0);
#endif
        }
    }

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
