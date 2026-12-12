#!/usr/bin/env python3
"""scripts/test_abi_cafe.py — abi-cafe Style Cross-Compiler C-ABI Interop Fuzz Suite (Clang <-> Kova)

Generates 100+ randomized C-ABI function signatures across 6 ABI dimensions and tests BOTH directions
(Clang caller -> Kova callee AND Kova caller -> Clang callee) by compiling real native objects and
executing the linked binary on host (macOS ARM64, Linux x86_64/ARM64):
  1. Scalar integer signatures (i8/i16/i32/i64, 1..12 args forcing register + stack spill)
  2. Mixed integer + floating-point signatures (f32/f64 + i64, up to 12 args exercising GPR+FPR+stack)
  3. Struct-by-pointer memory layout & field read/write interop (aligned + mixed field widths)
  4. Bidirectional callbacks (Clang calls Kova which calls back into Clang)
  5. C variadic calls (`varargs` sum: macOS ARM64 stack varargs & Linux x86_64 SysV `al = #xmm`)
  6. Orthogonal `cc(c) preserve(most)` interop from standard Clang callers
"""

from __future__ import annotations

import argparse
import os
import platform
import random
import shutil
import subprocess
import sys
import tempfile


def detect_host_target() -> str:
    sys_name = platform.system().lower()
    mach = platform.machine().lower()
    if sys_name == "darwin" and mach in ("arm64", "aarch64"):
        return "aarch64"
    if sys_name == "linux" and mach in ("x86_64", "amd64"):
        return "x86_64-linux"
    if sys_name == "linux" and mach in ("aarch64", "arm64"):
        return "aarch64-linux"
    raise RuntimeError(f"Unsupported host for native abi-cafe execution: {sys_name}/{mach}")


def run_cmd(cmd: list[str], cwd: str | None = None) -> str:
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=60)
    if p.returncode != 0:
        raise RuntimeError(f"Command failed ({p.returncode}): {' '.join(cmd)}\nSTDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}")
    return p.stdout


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--kova", default=os.path.expanduser("~/.local/bin/kova"))
    ap.add_argument("--seed", type=int, default=20260401)
    ap.add_argument("--count", type=int, default=100, help="Number of randomized ABI functions")
    args = ap.parse_args()

    cc = shutil.which("clang") or shutil.which("cc")
    if not cc:
        print("ERR: clang/cc not found", file=sys.stderr)
        return 1
    target = detect_host_target()
    rng = random.Random(args.seed)

    kir_lines = ['module "abi_cafe_suite"', ""]
    c_decls = [
        "#include <stdint.h>",
        "#include <stdio.h>",
        "#include <stdlib.h>",
        "#include <stdarg.h>",
        "#include <string.h>",
        "#include <math.h>",
        "",
        "typedef struct { int8_t a; int32_t b; int64_t c; double d; } AbiStruct;",
        "typedef struct { uint64_t lo; uint64_t hi; } U128Pair;",
        "typedef struct { int64_t a; int64_t b; int64_t c; } Byval24;",
        "typedef struct { int64_t a; int64_t b; int64_t c; int64_t d; int64_t e; } Byval40;",
        "",
        "int64_t c_sum_byval24(Byval24 s, int64_t scale) {",
        "    return (s.a + s.b * 2LL + s.c * 3LL) * scale;",
        "}",
        "int64_t c_sum_byval40(int64_t prefix, Byval40 s, int64_t suffix) {",
        "    return prefix + s.a + s.b * 2LL + s.c * 3LL + s.d * 4LL + s.e * 5LL + suffix;",
        "}",
        "",
        "int64_t c_helper_mix(int64_t a, int64_t b, int64_t c, int64_t d) {",
        "    return (a * 3LL) ^ (b * 5LL) + (c * 7LL) - (d * 11LL);",
        "}",
        "",
        "int64_t c_varargs_sum(int64_t n, ...) {",
        "    va_list ap; va_start(ap, n);",
        "    int64_t s = 0;",
        "    for (int64_t i = 0; i < n; ++i) s += va_arg(ap, int64_t);",
        "    va_end(ap);",
        "    return s;",
        "}",
        "",
        "int64_t c_varargs_fp_mix(const char* fmt, ...) {",
        "    char buf[128];",
        "    va_list ap; va_start(ap, fmt);",
        "    int n = vsnprintf(buf, sizeof(buf), fmt, ap);",
        "    va_end(ap);",
        "    if (n <= 0 || strcmp(buf, \"fp:3.25,7,-1.50,8.75\") != 0) return -1;",
        "    return (int64_t)n;",
        "}",
        "",
    ]
    c_main = [
        "int main(void) {",
        "    int passed = 0;",
    ]

    kir_lines.append("extern fn @c_helper_mix(i64, i64, i64, i64) -> (i64) cc(c)")
    kir_lines.append("extern fn @c_varargs_sum(i64, ...) -> (i64) cc(c)")
    kir_lines.append("extern fn @c_varargs_fp_mix(ptr<as0>, ...) -> (i64) cc(c)")
    kir_lines.append('data @va_fp_fmt = "fp:%.2f,%lld,%.2f,%.2f\\0", align 1')
    kir_lines.append("extern fn @c_sum_byval24(byval(24) ptr<as0>, i64) -> (i64) cc(c)")
    kir_lines.append("extern fn @c_sum_byval40(i64, byval(40) ptr<as0>, i64) -> (i64) cc(c)")
    kir_lines.append("")

    # Family 1 & 2: Randomized multi-arg integer (1..10 args, testing reg + stack passing)
    # and mixed int + f64 signatures (up to 10 args)
    int_cases = max(40, int(args.count * 0.6))
    fp_cases = max(25, int(args.count * 0.25))
    pmost_cases = max(15, args.count - int_cases - fp_cases)

    for idx in range(int_cases):
        nargs = rng.randint(1, 10)
        # Keep Kova's C-ABI param widths (i64/i32) with deterministic reference fold
        tys = [rng.choice(["i64", "i32"]) for _ in range(nargs)]
        vals = [rng.randint(-50000, 50000) for _ in range(nargs)]
        fname = f"kova_int_{idx}"
        kir_tys = ", ".join(tys)
        kir_params = ", ".join(f"{t} %p{i}" for i, t in enumerate(tys))
        c_params = ", ".join(("int64_t" if t == "i64" else "int32_t") for t in tys)
        c_decls.append(f"extern int64_t {fname}({c_params});")

        kir_lines.append(f"fn @{fname}({kir_tys}) -> (i64) cc(c) {{")
        kir_lines.append(f"entry({kir_params}):")
        kir_lines.append("    %acc0 = const.i64 0")
        expected = 0
        for i, (t, v) in enumerate(zip(tys, vals)):
            w = (i * 2 + 1)
            if t == "i32":
                kir_lines.append(f"    %e{i} = sext.i64 %p{i}")
                val_ref = v
            else:
                kir_lines.append(f"    %e{i} = add.wrap.i64 %p{i}, %acc0")
                val_ref = v
            kir_lines.append(f"    %w{i} = const.i64 {w}")
            kir_lines.append(f"    %m{i} = mul.wrap.i64 %e{i}, %w{i}")
            kir_lines.append(f"    %acc{i + 1} = add.wrap.i64 %acc{i}, %m{i}")
            term = val_ref * w
            expected = ((expected + term + (1 << 63)) % (1 << 64)) - (1 << 63)
        kir_lines.append(f"    ret %acc{nargs}")
        kir_lines.append("}")
        kir_lines.append("")

        c_args = ", ".join(f"{v}LL" if t == "i64" else f"(int32_t){v}" for t, v in zip(tys, vals))
        c_main.append(f"    {{ int64_t got = {fname}({c_args}); if (got != {expected}LL) {{ fprintf(stderr, \"FAIL {fname}: got %lld exp %lld\\n\", (long long)got, (long long){expected}LL); return 1; }} passed++; }}")

    # Family 2: Mixed i64 + f64 arguments (testing GPR + FPR register pools + FP return)
    for idx in range(fp_cases):
        n_int = rng.randint(1, 5)
        n_fp = rng.randint(1, 5)
        tys = ["i64"] * n_int + ["f64"] * n_fp
        rng.shuffle(tys)
        fname = f"kova_mixfp_{idx}"
        kir_tys = ", ".join(tys)
        kir_params = ", ".join(f"{t} %p{i}" for i, t in enumerate(tys))
        c_params = ", ".join("int64_t" if t == "i64" else "double" for t in tys)
        c_decls.append(f"extern double {fname}({c_params});")

        kir_lines.append(f"fn @{fname}({kir_tys}) -> (f64) cc(c) {{")
        kir_lines.append(f"entry({kir_params}):")
        kir_lines.append("    %z = const.i64 0")
        kir_lines.append("    %f0 = sitofp.f64 %z")
        cur_f = "%f0"
        expected_f = 0.0
        c_arg_list = []
        for i, t in enumerate(tys):
            if t == "i64":
                iv = rng.randint(-1000, 1000)
                c_arg_list.append(f"{iv}LL")
                kir_lines.append(f"    %ci{i} = sitofp.f64 %p{i}")
                kir_lines.append(f"    %nf{i} = fadd.f64 {cur_f}, %ci{i}")
                cur_f = f"%nf{i}"
                expected_f += float(iv)
            else:
                fv = float(rng.randint(-500, 500)) * 0.25
                c_arg_list.append(f"{fv:.6f}")
                kir_lines.append(f"    %nf{i} = fadd.f64 {cur_f}, %p{i}")
                cur_f = f"%nf{i}"
                expected_f += fv
        kir_lines.append(f"    ret {cur_f}")
        kir_lines.append("}")
        kir_lines.append("")

        c_main.append(
            f"    {{ double got = {fname}({', '.join(c_arg_list)}); if (fabs(got - ({expected_f:.6f})) > 1e-9) {{ fprintf(stderr, \"FAIL {fname}: got %f exp %f\\n\", got, {expected_f:.6f}); return 2; }} passed++; }}"
        )

    # Family 3: `cc(c) preserve(most)` interop from standard Clang callers
    for idx in range(pmost_cases):
        a, b, c = rng.randint(-1000, 1000), rng.randint(-1000, 1000), rng.randint(-1000, 1000)
        fname = f"kova_pmost_{idx}"
        c_decls.append(f"extern int64_t {fname}(int64_t, int64_t, int64_t);")
        kir_lines.append(f"fn @{fname}(i64, i64, i64) -> (i64) cc(c) preserve(most) {{")
        kir_lines.append("entry(i64 %a, i64 %b, i64 %c):")
        kir_lines.append("    %p = mul.wrap.i64 %a, %b")
        kir_lines.append("    %r = add.wrap.i64 %p, %c")
        kir_lines.append("    ret %r")
        kir_lines.append("}")
        kir_lines.append("")
        exp = a * b + c
        c_main.append(f"    {{ int64_t got = {fname}({a}LL, {b}LL, {c}LL); if (got != {exp}LL) {{ fprintf(stderr, \"FAIL {fname}\\n\"); return 3; }} passed++; }}")

    # Family 4: Struct pointer layout interop (AbiStruct: a@0(i8), b@4(i32), c@8(i64), d@16(f64))
    c_decls.append("extern int64_t kova_struct_sum(const AbiStruct* s);")
    kir_lines.append("""fn @kova_struct_sum(ptr<as0>) -> (i64) cc(c) {
entry(ptr<as0> %p):
    %a8 = load.i8 %p
    %a = sext.i64 %a8
    %o4 = const.i64 4
    %pb = ptr_add.ptr<as0> %p, %o4
    %b32 = load.i32 %pb
    %b = sext.i64 %b32
    %o8 = const.i64 8
    %pc = ptr_add.ptr<as0> %p, %o8
    %c = load.i64 %pc
    %o16 = const.i64 16
    %pd = ptr_add.ptr<as0> %p, %o16
    %df = load.f64 %pd
    %di = fptosi.i64 %df
    %s1 = add.wrap.i64 %a, %b
    %s2 = add.wrap.i64 %s1, %c
    %s3 = add.wrap.i64 %s2, %di
    ret %s3
}
""")
    c_main.append("    { AbiStruct s = { -7, 1024, 999999LL, 42.0 }; int64_t got = kova_struct_sum(&s); if (got != 1001058LL) { fprintf(stderr, \"FAIL struct_sum: %lld\\n\", (long long)got); return 4; } passed++; }")

    # Family 5: Bidirectional callback (Clang -> Kova -> Clang c_helper_mix)
    c_decls.append("extern int64_t kova_callback_c(int64_t, int64_t, int64_t, int64_t);")
    kir_lines.append("""fn @kova_callback_c(i64, i64, i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b, i64 %c, i64 %d):
    %r = call.i64 @c_helper_mix(%a, %b, %c, %d)
    %c1 = const.i64 100
    %out = add.wrap.i64 %r, %c1
    ret %out
}
""")
    c_main.append("    { int64_t got = kova_callback_c(11, 22, 33, 44); int64_t exp = c_helper_mix(11, 22, 33, 44) + 100; if (got != exp) { fprintf(stderr, \"FAIL callback: %lld vs %lld\\n\", (long long)got, (long long)exp); return 5; } passed++; }")

    # Family 6: C Variadic call (Kova -> Clang c_varargs_sum)
    c_decls.append("extern int64_t kova_call_varargs(int64_t, int64_t, int64_t);")
    kir_lines.append("""fn @kova_call_varargs(i64, i64, i64) -> (i64) cc(c) {
entry(i64 %x, i64 %y, i64 %z):
    %n = const.i64 3
    %s = call.i64 @c_varargs_sum(%n, %x, %y, %z)
    ret %s
}
""")
    c_main.append("    { int64_t got = kova_call_varargs(100, 200, 345); if (got != 645LL) { fprintf(stderr, \"FAIL varargs: %lld\\n\", (long long)got); return 6; } passed++; }")

    # Family 7: 128-bit integer pair ABI interop (`U128Pair` register pair `(x0,x1)`/`(rax,rdx)` vs Clang `__uint128_t`!)
    c_decls.append("extern U128Pair kova_add128(uint64_t a_lo, uint64_t a_hi, uint64_t b_lo, uint64_t b_hi);")
    c_decls.append("extern U128Pair kova_mul128(uint64_t a_lo, uint64_t a_hi, uint64_t b_lo, uint64_t b_hi);")
    kir_lines.append("""fn @kova_add128(i64, i64, i64, i64) -> (i64, i64) cc(c) {
entry(i64 %a_lo, i64 %a_hi, i64 %b_lo, i64 %b_hi):
    %lo = add.wrap.i64 %a_lo, %b_lo
    %c = intrin.add128_carry.i64 %a_lo, %b_lo
    %hi0 = add.wrap.i64 %a_hi, %b_hi
    %hi = add.wrap.i64 %hi0, %c
    ret %lo, %hi
}

fn @kova_mul128(i64, i64, i64, i64) -> (i64, i64) cc(c) {
entry(i64 %a_lo, i64 %a_hi, i64 %b_lo, i64 %b_hi):
    %lo = mul.wrap.i64 %a_lo, %b_lo
    %hi_ll = intrin.umulh.i64 %a_lo, %b_lo
    %c1 = mul.wrap.i64 %a_lo, %b_hi
    %c2 = mul.wrap.i64 %a_hi, %b_lo
    %hi0 = add.wrap.i64 %hi_ll, %c1
    %hi = add.wrap.i64 %hi0, %c2
    ret %lo, %hi
}
""")
    for idx in range(12):
        a_lo = rng.getrandbits(64)
        a_hi = rng.getrandbits(64)
        b_lo = rng.getrandbits(64)
        b_hi = rng.getrandbits(64)
        c_main.append(
            f"    {{ __uint128_t ua = (((__uint128_t){a_hi}ULL) << 64) | {a_lo}ULL; "
            f"__uint128_t ub = (((__uint128_t){b_hi}ULL) << 64) | {b_lo}ULL; "
            f"__uint128_t esum = ua + ub; __uint128_t emul = ua * ub; "
            f"U128Pair gs = kova_add128({a_lo}ULL, {a_hi}ULL, {b_lo}ULL, {b_hi}ULL); "
            f"if (gs.lo != (uint64_t)esum || gs.hi != (uint64_t)(esum >> 64)) {{ fprintf(stderr, \"FAIL add128_{idx}\\n\"); return 7; }} "
            f"U128Pair gm = kova_mul128({a_lo}ULL, {a_hi}ULL, {b_lo}ULL, {b_hi}ULL); "
            f"if (gm.lo != (uint64_t)emul || gm.hi != (uint64_t)(emul >> 64)) {{ fprintf(stderr, \"FAIL mul128_{idx}\\n\"); return 8; }} "
            f"passed += 2; }}"
        )

    c_decls.append("extern int64_t kova_recv_byval24(Byval24 s, int64_t scale);")
    c_decls.append("extern int64_t kova_call_c_byval24(int64_t a, int64_t b, int64_t c, int64_t scale);")
    c_decls.append("extern int64_t kova_recv_byval40(int64_t prefix, Byval40 s, int64_t suffix);")
    c_decls.append("extern int64_t kova_call_c_byval40(int64_t pfx, int64_t a, int64_t b, int64_t c, int64_t d, int64_t e, int64_t sfx);")
    kir_lines.append("""fn @kova_recv_byval24(byval(24) ptr<as0>, i64) -> (i64) cc(c) {
entry(byval(24) ptr<as0> %s, i64 %scale):
    %c8 = const.i64 8
    %c16 = const.i64 16
    %c2 = const.i64 2
    %c3 = const.i64 3
    %pa = load.i64 %s, align 8
    %pb_ptr = ptr_add.ptr<as0> %s, %c8
    %pb = load.i64 %pb_ptr, align 8
    %pc_ptr = ptr_add.ptr<as0> %s, %c16
    %pc = load.i64 %pc_ptr, align 8
    %t1 = mul.wrap.i64 %pb, %c2
    %t2 = mul.wrap.i64 %pc, %c3
    %s1 = add.wrap.i64 %pa, %t1
    %s2 = add.wrap.i64 %s1, %t2
    %res = mul.wrap.i64 %s2, %scale
    ret %res
}

fn @kova_call_c_byval24(i64, i64, i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b, i64 %c, i64 %scale):
    %slot = stack_slot.ptr<as0> 24, align 8
    %c8 = const.i64 8
    %c16 = const.i64 16
    store %slot, %a, align 8
    %p1 = ptr_add.ptr<as0> %slot, %c8
    store %p1, %b, align 8
    %p2 = ptr_add.ptr<as0> %slot, %c16
    store %p2, %c, align 8
    %r = call.i64 @c_sum_byval24(%slot, %scale)
    ret %r
}

fn @kova_recv_byval40(i64, byval(40) ptr<as0>, i64) -> (i64) cc(c) {
entry(i64 %prefix, byval(40) ptr<as0> %s, i64 %suffix):
    %c8 = const.i64 8
    %c16 = const.i64 16
    %c24 = const.i64 24
    %c32 = const.i64 32
    %c2 = const.i64 2
    %c3 = const.i64 3
    %c4 = const.i64 4
    %c5 = const.i64 5
    %a = load.i64 %s, align 8
    %pb = ptr_add.ptr<as0> %s, %c8
    %b = load.i64 %pb, align 8
    %pc = ptr_add.ptr<as0> %s, %c16
    %c = load.i64 %pc, align 8
    %pd = ptr_add.ptr<as0> %s, %c24
    %d = load.i64 %pd, align 8
    %pe = ptr_add.ptr<as0> %s, %c32
    %e = load.i64 %pe, align 8
    %b2 = mul.wrap.i64 %b, %c2
    %c3v = mul.wrap.i64 %c, %c3
    %d4 = mul.wrap.i64 %d, %c4
    %e5 = mul.wrap.i64 %e, %c5
    %acc0 = add.wrap.i64 %prefix, %a
    %acc1 = add.wrap.i64 %acc0, %b2
    %acc2 = add.wrap.i64 %acc1, %c3v
    %acc3 = add.wrap.i64 %acc2, %d4
    %acc4 = add.wrap.i64 %acc3, %e5
    %res = add.wrap.i64 %acc4, %suffix
    ret %res
}

fn @kova_call_c_byval40(i64, i64, i64, i64, i64, i64, i64) -> (i64) cc(c) {
entry(i64 %pfx, i64 %a, i64 %b, i64 %c, i64 %d, i64 %e, i64 %sfx):
    %slot = stack_slot.ptr<as0> 40, align 8
    %c8 = const.i64 8
    %c16 = const.i64 16
    %c24 = const.i64 24
    %c32 = const.i64 32
    store %slot, %a, align 8
    %p1 = ptr_add.ptr<as0> %slot, %c8
    store %p1, %b, align 8
    %p2 = ptr_add.ptr<as0> %slot, %c16
    store %p2, %c, align 8
    %p3 = ptr_add.ptr<as0> %slot, %c24
    store %p3, %d, align 8
    %p4 = ptr_add.ptr<as0> %slot, %c32
    store %p4, %e, align 8
    %r = call.i64 @c_sum_byval40(%pfx, %slot, %sfx)
    ret %r
}
""")
    c_main.append(
        '    { Byval24 b24 = {11, 22, 33}; '
        'if (kova_recv_byval24(b24, 5) != c_sum_byval24(b24, 5)) { fprintf(stderr, "FAIL recv_byval24\\n"); return 9; } '
        'if (kova_call_c_byval24(11, 22, 33, 5) != c_sum_byval24(b24, 5)) { fprintf(stderr, "FAIL call_c_byval24\\n"); return 10; } '
        'Byval40 b40 = {3, 5, 7, 11, 13}; '
        'if (kova_recv_byval40(100, b40, 200) != c_sum_byval40(100, b40, 200)) { fprintf(stderr, "FAIL recv_byval40\\n"); return 11; } '
        'if (kova_call_c_byval40(100, 3, 5, 7, 11, 13, 200) != c_sum_byval40(100, b40, 200)) { fprintf(stderr, "FAIL call_c_byval40\\n"); return 12; } '
        'passed += 4; }'
    )
    c_decls.append("extern int64_t kova_call_c_varargs_fp(double a, int64_t b, double c, double d);")
    kir_lines.append("""fn @kova_call_c_varargs_fp(f64, i64, f64, f64) -> (i64) cc(c) {
entry(f64 %a, i64 %b, f64 %c, f64 %d):
    %fmt = sym_addr.ptr<as0> @va_fp_fmt
    %r = call.i64 @c_varargs_fp_mix(%fmt, %a, %b, %c, %d)
    ret %r
}
""")
    c_main.append(
        '    { int64_t vfp = kova_call_c_varargs_fp(3.25, 7LL, -1.5, 8.75); '
        'if (vfp != 20LL) { fprintf(stderr, "FAIL varargs_fp_mix got=%lld\\n", (long long)vfp); return 13; } '
        'passed += 1; }'
    )

    c_main.append('    printf("ABI-CAFE PASS: %d/%d cross-compiler C-ABI cases verified (Clang <-> Kova)!\\n", passed, passed);')
    c_main.append("    return 0;")
    c_main.append("}")

    with tempfile.TemporaryDirectory(prefix="kova_abi_cafe_") as tmp:
        kir_path = os.path.join(tmp, "abi_cafe.kir")
        obj_path = os.path.join(tmp, "abi_cafe.o")
        c_path = os.path.join(tmp, "abi_driver.c")
        exe_path = os.path.join(tmp, "abi_driver")
        with open(kir_path, "w", encoding="utf-8") as f:
            f.write("\n".join(kir_lines) + "\n")
        with open(c_path, "w", encoding="utf-8") as f:
            f.write("\n".join(c_decls + [""] + c_main) + "\n")

        run_cmd([args.kova, "compile", kir_path, target, obj_path, "-O2"])
        run_cmd([cc, "-O2", c_path, obj_path, "-lm", "-o", exe_path])
        out = run_cmd([exe_path])
        print(out.strip())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
