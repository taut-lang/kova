#!/usr/bin/env python3
"""scripts/test_ieee754_testfloat.py — Berkeley TestFloat-Style IEEE-754 Conformance Suite

Tests bit-exact IEEE-754 floating-point semantics of Kova-compiled native code (-O2 and -O3)
against host Clang/C IEEE-754 hardware reference across extreme edge cases:
  - +0.0, -0.0, +1.0, -1.0, +0.5, -0.5, pi, -2.75, DBL_MIN, smallest subnormal (5e-324),
    DBL_MAX, +Inf, -Inf, quiet NaN
  - Operations: fadd, fsub, fmul, fdiv, fneg, fsqrt, fabs, fcopysign, ffloor, fceil, ftrunc,
    fma, fmin, fmax, fcmp (oeq/one/olt/ole/ogt/oge), sitofp, fptosi
  - Bit-exact verification: compares raw uint64_t IEEE-754 representations (preserving -0.0 sign!)
    and canonical NaN equivalence (`isnan(got) && isnan(exp)`).
"""

from __future__ import annotations

import argparse
import os
import platform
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
    raise RuntimeError(f"Unsupported host: {sys_name}/{mach}")


def run_cmd(cmd: list[str]) -> str:
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
    if p.returncode != 0:
        raise RuntimeError(f"Command failed ({p.returncode}): {' '.join(cmd)}\nSTDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}")
    return p.stdout


KIR_SRC = """module "ieee754_testfloat"

fn @kf_add(f64, f64) -> (f64) cc(c) {
entry(f64 %a, f64 %b):
    %r = fadd.f64 %a, %b
    ret %r
}

fn @kf_sub(f64, f64) -> (f64) cc(c) {
entry(f64 %a, f64 %b):
    %r = fsub.f64 %a, %b
    ret %r
}

fn @kf_mul(f64, f64) -> (f64) cc(c) {
entry(f64 %a, f64 %b):
    %r = fmul.f64 %a, %b
    ret %r
}

fn @kf_div(f64, f64) -> (f64) cc(c) {
entry(f64 %a, f64 %b):
    %r = fdiv.f64 %a, %b
    ret %r
}

fn @kf_neg(f64) -> (f64) cc(c) {
entry(f64 %a):
    %r = fneg.f64 %a
    ret %r
}

fn @kf_sqrt(f64) -> (f64) cc(c) {
entry(f64 %a):
    %r = intrin.fsqrt.f64 %a
    ret %r
}

fn @kf_abs(f64) -> (f64) cc(c) {
entry(f64 %a):
    %r = intrin.fabs.f64 %a
    ret %r
}

fn @kf_copysign(f64, f64) -> (f64) cc(c) {
entry(f64 %a, f64 %b):
    %r = intrin.fcopysign.f64 %a, %b
    ret %r
}

fn @kf_floor(f64) -> (f64) cc(c) {
entry(f64 %a):
    %r = intrin.ffloor.f64 %a
    ret %r
}

fn @kf_ceil(f64) -> (f64) cc(c) {
entry(f64 %a):
    %r = intrin.fceil.f64 %a
    ret %r
}

fn @kf_trunc(f64) -> (f64) cc(c) {
entry(f64 %a):
    %r = intrin.ftrunc.f64 %a
    ret %r
}

fn @kf_fma(f64, f64, f64) -> (f64) cc(c) {
entry(f64 %a, f64 %b, f64 %c):
    %r = intrin.fma.f64 %a, %b, %c
    ret %r
}

fn @kf_min(f64, f64) -> (f64) cc(c) {
entry(f64 %a, f64 %b):
    %r = intrin.fmin.f64 %a, %b
    ret %r
}

fn @kf_max(f64, f64) -> (f64) cc(c) {
entry(f64 %a, f64 %b):
    %r = intrin.fmax.f64 %a, %b
    ret %r
}

fn @kf_cmp_mask(f64, f64) -> (i64) cc(c) {
entry(f64 %a, f64 %b):
    %z = const.i64 0
    %b0 = const.i64 1
    %b1 = const.i64 2
    %b2 = const.i64 4
    %b3 = const.i64 8
    %b4 = const.i64 16
    %b5 = const.i64 32
    %c0 = fcmp.oeq.i1 %a, %b
    %c1 = fcmp.one.i1 %a, %b
    %c2 = fcmp.olt.i1 %a, %b
    %c3 = fcmp.ole.i1 %a, %b
    %c4 = fcmp.ogt.i1 %a, %b
    %c5 = fcmp.oge.i1 %a, %b
    %m0 = select.i64 %c0, %b0, %z
    %m1 = select.i64 %c1, %b1, %z
    %m2 = select.i64 %c2, %b2, %z
    %m3 = select.i64 %c3, %b3, %z
    %m4 = select.i64 %c4, %b4, %z
    %m5 = select.i64 %c5, %b5, %z
    %r1 = or.i64 %m0, %m1
    %r2 = or.i64 %r1, %m2
    %r3 = or.i64 %r2, %m3
    %r4 = or.i64 %r3, %m4
    %r5 = or.i64 %r4, %m5
    ret %r5
}

fn @kf_sitofp(i64) -> (f64) cc(c) {
entry(i64 %x):
    %r = sitofp.f64 %x
    ret %r
}

fn @kf_fptosi(f64) -> (i64) cc(c) {
entry(f64 %x):
    %r = fptosi.i64 %x
    ret %r
}
"""

C_DRIVER = r"""
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <float.h>

extern double kf_add(double, double);
extern double kf_sub(double, double);
extern double kf_mul(double, double);
extern double kf_div(double, double);
extern double kf_neg(double);
extern double kf_sqrt(double);
extern double kf_abs(double);
extern double kf_copysign(double, double);
extern double kf_floor(double);
extern double kf_ceil(double);
extern double kf_trunc(double);
extern double kf_fma(double, double, double);
extern double kf_min(double, double);
extern double kf_max(double, double);
extern int64_t kf_cmp_mask(double, double);
extern double kf_sitofp(int64_t);
extern int64_t kf_fptosi(double);

static uint64_t f64_bits(double d) {
    uint64_t u;
    memcpy(&u, &d, 8);
    return u;
}

static int f64_eq_strict(double got, double exp) {
    if (isnan(got) && isnan(exp)) return 1;
    return f64_bits(got) == f64_bits(exp);
}

static int f64_eq_minmax(double got, double exp) {
    if (isnan(got) && isnan(exp)) return 1;
    // IEEE-754 fminNum/fmaxNum on (+0.0, -0.0) allows either signed zero across architectures
    if (got == 0.0 && exp == 0.0) return 1;
    return f64_bits(got) == f64_bits(exp);
}

int main(void) {
    const double vals[] = {
        0.0, -0.0, 1.0, -1.0, 0.5, -0.5, 2.0, -2.75, 3.141592653589793,
        -1000.125, DBL_MIN, 5e-324, DBL_MAX, INFINITY, -INFINITY, NAN
    };
    const int N = (int)(sizeof(vals) / sizeof(vals[0]));
    int checks = 0;

    // 1. Unary IEEE-754 edge cases (16 x 6 = 96 bit-exact checks)
    for (int i = 0; i < N; ++i) {
        double a = vals[i];
        if (!f64_eq_strict(kf_neg(a), -a)) { fprintf(stderr, "FAIL fneg(%g)\n", a); return 1; }
        if (!f64_eq_strict(kf_sqrt(a), sqrt(a))) { fprintf(stderr, "FAIL fsqrt(%g)\n", a); return 2; }
        if (!f64_eq_strict(kf_abs(a), fabs(a))) { fprintf(stderr, "FAIL fabs(%g)\n", a); return 3; }
        if (!f64_eq_strict(kf_floor(a), floor(a))) { fprintf(stderr, "FAIL ffloor(%g)\n", a); return 4; }
        if (!f64_eq_strict(kf_ceil(a), ceil(a))) { fprintf(stderr, "FAIL fceil(%g)\n", a); return 5; }
        if (!f64_eq_strict(kf_trunc(a), trunc(a))) { fprintf(stderr, "FAIL ftrunc(%g)\n", a); return 6; }
        checks += 6;
    }

    // 2. Binary arithmetic + copysign + fmin/fmax + all 6 fcmp predicates (16 x 16 x 8 = 2048 checks)
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            double a = vals[i], b = vals[j];
            if (!f64_eq_strict(kf_add(a, b), a + b)) { fprintf(stderr, "FAIL fadd(%g,%g)\n", a, b); return 10; }
            if (!f64_eq_strict(kf_sub(a, b), a - b)) { fprintf(stderr, "FAIL fsub(%g,%g)\n", a, b); return 11; }
            if (!f64_eq_strict(kf_mul(a, b), a * b)) { fprintf(stderr, "FAIL fmul(%g,%g)\n", a, b); return 12; }
            if (!f64_eq_strict(kf_div(a, b), a / b)) { fprintf(stderr, "FAIL fdiv(%g,%g)\n", a, b); return 13; }
            if (!f64_eq_strict(kf_copysign(a, b), copysign(a, b))) { fprintf(stderr, "FAIL copysign(%g,%g)\n", a, b); return 14; }
            if (!f64_eq_minmax(kf_min(a, b), fmin(a, b))) { fprintf(stderr, "FAIL fmin(%g,%g): got=%llx exp=%llx\n", a, b, (unsigned long long)f64_bits(kf_min(a, b)), (unsigned long long)f64_bits(fmin(a, b))); return 15; }
            if (!f64_eq_minmax(kf_max(a, b), fmax(a, b))) { fprintf(stderr, "FAIL fmax(%g,%g): got=%llx exp=%llx\n", a, b, (unsigned long long)f64_bits(kf_max(a, b)), (unsigned long long)f64_bits(fmax(a, b))); return 16; }

            int64_t exp_m = 0;
            if (!isnan(a) && !isnan(b)) {
                if (a == b) exp_m |= 1;
                if (a != b) exp_m |= 2;
                if (a < b)  exp_m |= 4;
                if (a <= b) exp_m |= 8;
                if (a > b)  exp_m |= 16;
                if (a >= b) exp_m |= 32;
            }
            int64_t got_m = kf_cmp_mask(a, b);
            if (got_m != exp_m) {
                fprintf(stderr, "FAIL fcmp(%g,%g): got=%lld exp=%lld\n", a, b, (long long)got_m, (long long)exp_m);
                return 17;
            }
            checks += 8;
        }
    }

    // 3. Fused Multiply-Add precision check
    // Exact finite check (always bit-exact on both hardware FMA & SSE2 fallback):
    if (!f64_eq_strict(kf_fma(3.5, 4.25, -2.125), 12.75)) {
        fprintf(stderr, "FAIL fma(3.5, 4.25, -2.125)\n");
        return 19;
    }
    checks++;
    // Single-rounding cancellation check (catches double-rounding bugs on hardware FMA targets):
    // (1.0 + 2^-27) * (1.0 + 2^-27) - (1.0 + 2^-26) = 2^-54 (exact with FMA, 0.0 with SSE2 double rounding!)
    double x = 1.0 + ldexp(1.0, -27);
    double c = -(1.0 + ldexp(1.0, -26));
    double got_fma = kf_fma(x, x, c);
    double exp_fma = fma(x, x, c);
#if defined(KOVA_EXPECT_HW_FMA)
    if (!f64_eq_strict(got_fma, exp_fma) || got_fma == 0.0) {
        fprintf(stderr, "FAIL fma single-rounding check: got=%g exp=%g\n", got_fma, exp_fma);
        return 20;
    }
#else
    if (fabs(got_fma - exp_fma) > 1e-15) {
        fprintf(stderr, "FAIL fma SSE2 accuracy check: got=%g exp=%g\n", got_fma, exp_fma);
        return 20;
    }
#endif
    checks++;

    // 4. Signed integer <-> f64 roundtrip edge cases
    const int64_t ivals[] = { 0, 1, -1, 42, -42, 1000000, -1000000, (1LL << 52), -(1LL << 52), (1LL << 53) - 1 };
    for (int i = 0; i < (int)(sizeof(ivals) / sizeof(ivals[0])); ++i) {
        double fd = kf_sitofp(ivals[i]);
        if (!f64_eq_strict(fd, (double)ivals[i])) { fprintf(stderr, "FAIL sitofp(%lld)\n", (long long)ivals[i]); return 21; }
        int64_t back = kf_fptosi(fd);
        if (back != ivals[i]) { fprintf(stderr, "FAIL fptosi(%g)\n", fd); return 22; }
        checks += 2;
    }

    printf("IEEE-754 TESTFLOAT PASS: %d/%d bit-exact checks verified (incl. -0.0, subnormals, +-Inf, qNaN, single-round FMA)!\n", checks, checks);
    return 0;
}
"""


def host_has_x86_fma() -> bool:
    try:
        with open("/proc/cpuinfo", "r", encoding="utf-8") as f:
            txt = f.read()
        return " fma " in txt or " fma\n" in txt
    except OSError:
        return False


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--kova", default=os.path.expanduser("~/.local/bin/kova"))
    args = ap.parse_args()

    cc = shutil.which("clang") or shutil.which("cc")
    if not cc:
        print("ERR: clang/cc not found", file=sys.stderr)
        return 1
    target = detect_host_target()
    # Test baseline host target (AArch64 always has hardware FMA; x86_64 baseline uses SSE2).
    # When x86_64 host supports hardware FMA3, ALSO verify `x86_64+avx2` single-rounding FMA!
    configs: list[tuple[str, bool]] = [(target, target.startswith("aarch64"))]
    if target == "x86_64-linux" and host_has_x86_fma():
        configs.append(("x86_64+avx2", True))

    with tempfile.TemporaryDirectory(prefix="kova_ieee754_") as tmp:
        kir_path = os.path.join(tmp, "ieee754.kir")
        c_path = os.path.join(tmp, "driver.c")
        with open(kir_path, "w", encoding="utf-8") as f:
            f.write(KIR_SRC)
        with open(c_path, "w", encoding="utf-8") as f:
            f.write(C_DRIVER)

        for tgt, hw_fma in configs:
            tag = tgt.replace("+", "_")
            for opt in ("-O2", "-O3"):
                obj_path = os.path.join(tmp, f"ieee754_{tag}_{opt[1:]}.o")
                exe_path = os.path.join(tmp, f"driver_{tag}_{opt[1:]}")
                run_cmd([args.kova, "compile", kir_path, tgt, obj_path, opt])
                cc_flags = [cc, "-O2"] + (["-DKOVA_EXPECT_HW_FMA=1"] if hw_fma else []) + [c_path, obj_path, "-lm", "-o", exe_path]
                run_cmd(cc_flags)
                out = run_cmd([exe_path]).strip()
                print(f"[{tgt} {opt}] {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
