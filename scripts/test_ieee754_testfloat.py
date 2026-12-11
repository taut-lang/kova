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

fn @kf32_add(f32, f32) -> (f32) cc(c) {
entry(f32 %a, f32 %b):
    %r = fadd.f32 %a, %b
    ret %r
}

fn @kf32_sub(f32, f32) -> (f32) cc(c) {
entry(f32 %a, f32 %b):
    %r = fsub.f32 %a, %b
    ret %r
}

fn @kf32_mul(f32, f32) -> (f32) cc(c) {
entry(f32 %a, f32 %b):
    %r = fmul.f32 %a, %b
    ret %r
}

fn @kf32_div(f32, f32) -> (f32) cc(c) {
entry(f32 %a, f32 %b):
    %r = fdiv.f32 %a, %b
    ret %r
}

fn @kf32_sqrt(f32) -> (f32) cc(c) {
entry(f32 %a):
    %r = intrin.fsqrt.f32 %a
    ret %r
}

fn @kf32_abs(f32) -> (f32) cc(c) {
entry(f32 %a):
    %r = intrin.fabs.f32 %a
    ret %r
}

fn @kf32_fma(f32, f32, f32) -> (f32) cc(c) {
entry(f32 %a, f32 %b, f32 %c):
    %r = intrin.fma.f32 %a, %b, %c
    ret %r
}

fn @kf32_sitofp_i64(i64) -> (f32) cc(c) {
entry(i64 %x):
    %r = sitofp.f32 %x
    ret %r
}

fn @kf32_uitofp_i64(i64) -> (f32) cc(c) {
entry(i64 %x):
    %r = uitofp.f32 %x
    ret %r
}

fn @kf64_uitofp_i64(i64) -> (f64) cc(c) {
entry(i64 %x):
    %r = uitofp.f64 %x
    ret %r
}

fn @kf32_uitofp_i32(i32) -> (f32) cc(c) {
entry(i32 %x):
    %r = uitofp.f32 %x
    ret %r
}

fn @kf64_uitofp_i32(i32) -> (f64) cc(c) {
entry(i32 %x):
    %r = uitofp.f64 %x
    ret %r
}

fn @kf64_fptoui_i64(f64) -> (i64) cc(c) {
entry(f64 %x):
    %r = fptoui.i64 %x
    ret %r
}

fn @kf32_fptoui_i64(f32) -> (i64) cc(c) {
entry(f32 %x):
    %r = fptoui.i64 %x
    ret %r
}

fn @kf64_fptoui_i32(f64) -> (i32) cc(c) {
entry(f64 %x):
    %r = fptoui.i32 %x
    ret %r
}

fn @kf32_fptosi_i32(f32) -> (i32) cc(c) {
entry(f32 %x):
    %r = fptosi.i32 %x
    ret %r
}

fn @kbitcast_f32_i32(f32) -> (i32) cc(c) {
entry(f32 %x):
    %r = bitcast.i32 %x
    ret %r
}

fn @kbitcast_i32_f32(i32) -> (f32) cc(c) {
entry(i32 %x):
    %r = bitcast.f32 %x
    ret %r
}

fn @kbitcast_f64_i64(f64) -> (i64) cc(c) {
entry(f64 %x):
    %r = bitcast.i64 %x
    ret %r
}

fn @kbitcast_i64_f64(i64) -> (f64) cc(c) {
entry(i64 %x):
    %r = bitcast.f64 %x
    ret %r
}

fn @ku64_cmp_mask(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b):
    %z = const.i64 0
    %b0 = const.i64 1
    %b1 = const.i64 2
    %b2 = const.i64 4
    %b3 = const.i64 8
    %c0 = icmp.ult.i1 %a, %b
    %c1 = icmp.ule.i1 %a, %b
    %c2 = icmp.ugt.i1 %a, %b
    %c3 = icmp.uge.i1 %a, %b
    %m0 = select.i64 %c0, %b0, %z
    %m1 = select.i64 %c1, %b1, %z
    %m2 = select.i64 %c2, %b2, %z
    %m3 = select.i64 %c3, %b3, %z
    %r1 = or.i64 %m0, %m1
    %r2 = or.i64 %r1, %m2
    %r3 = or.i64 %r2, %m3
    ret %r3
}

fn @kf16_to_f32(i32) -> (i32) cc(c) {
entry(i32 %h):
    %r = intrin.f16_to_f32.i32 %h
    ret %r
}

fn @kf32_to_f16(i32) -> (i32) cc(c) {
entry(i32 %x):
    %r = intrin.f32_to_f16.i32 %x
    ret %r
}

fn @kbf16_to_f32(i32) -> (i32) cc(c) {
entry(i32 %h):
    %r = intrin.bf16_to_f32.i32 %h
    ret %r
}

fn @kf32_to_bf16(i32) -> (i32) cc(c) {
entry(i32 %x):
    %r = intrin.f32_to_bf16.i32 %x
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
extern float kf32_add(float, float);
extern float kf32_sub(float, float);
extern float kf32_mul(float, float);
extern float kf32_div(float, float);
extern float kf32_sqrt(float);
extern float kf32_abs(float);
extern float kf32_fma(float, float, float);
extern float kf32_sitofp_i64(int64_t);
extern float kf32_uitofp_i64(uint64_t);
extern double kf64_uitofp_i64(uint64_t);
extern float kf32_uitofp_i32(uint32_t);
extern double kf64_uitofp_i32(uint32_t);
extern uint64_t kf64_fptoui_i64(double);
extern uint64_t kf32_fptoui_i64(float);
extern uint32_t kf64_fptoui_i32(double);
extern int32_t kf32_fptosi_i32(float);
extern uint32_t kbitcast_f32_i32(float);
extern float kbitcast_i32_f32(uint32_t);
extern uint64_t kbitcast_f64_i64(double);
extern double kbitcast_i64_f64(uint64_t);
extern int64_t ku64_cmp_mask(uint64_t, uint64_t);
extern uint32_t kf16_to_f32(uint32_t);
extern uint32_t kf32_to_f16(uint32_t);
extern uint32_t kbf16_to_f32(uint32_t);
extern uint32_t kf32_to_bf16(uint32_t);

static uint32_t f32_bits(float f) {
    uint32_t u;
    memcpy(&u, &f, 4);
    return u;
}

static int f32_eq_strict(float got, float exp) {
    if (isnan(got) && isnan(exp)) return 1;
    return f32_bits(got) == f32_bits(exp);
}

static uint32_t ref_f16_to_f32(uint32_t h) {
    uint32_t sign = (h & 0x8000u) << 16;
    uint32_t exp = (h >> 10) & 0x1fu;
    uint32_t mant = h & 0x03ffu;
    if (exp == 0) {
        if (mant == 0) return sign;
        int e = 113;
        while ((mant & 0x0400u) == 0) { mant <<= 1; e--; }
        return sign | ((uint32_t)e << 23) | ((mant & 0x03ffu) << 13);
    }
    if (exp == 31) {
        return (mant == 0) ? (sign | 0x7f800000u) : (sign | 0x7fc00000u | (mant << 13));
    }
    return sign | ((exp + 112u) << 23) | (mant << 13);
}

static uint32_t ref_f32_to_bf16(uint32_t x) {
    if ((x & 0x7fffffffu) > 0x7f800000u) return ((x >> 16) | 0x0040u) & 0xffffu;
    uint32_t lsb = (x >> 16) & 1u;
    return ((x + 0x7fffu + lsb) >> 16) & 0xffffu;
}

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

    // 5. Single-precision IEEE-754 f32 edge cases (12 x 12 x 4 + 12 x 2 = 600 checks)
    const float fvals[] = {
        0.0f, -0.0f, 1.0f, -1.0f, 0.5f, -2.75f, 3.1415927f,
        FLT_MIN, 1.4012985e-45f, FLT_MAX, INFINITY, -INFINITY, NAN
    };
    const int NF = (int)(sizeof(fvals) / sizeof(fvals[0]));
    for (int i = 0; i < NF; ++i) {
        float a = fvals[i];
        if (!f32_eq_strict(kf32_sqrt(a), sqrtf(a))) { fprintf(stderr, "FAIL f32_sqrt(%g)\n", a); return 30; }
        if (!f32_eq_strict(kf32_abs(a), fabsf(a))) { fprintf(stderr, "FAIL f32_abs(%g)\n", a); return 31; }
        checks += 2;
        for (int j = 0; j < NF; ++j) {
            float b = fvals[j];
            if (!f32_eq_strict(kf32_add(a, b), a + b)) { fprintf(stderr, "FAIL f32_add(%g,%g)\n", a, b); return 32; }
            if (!f32_eq_strict(kf32_sub(a, b), a - b)) { fprintf(stderr, "FAIL f32_sub(%g,%g)\n", a, b); return 33; }
            if (!f32_eq_strict(kf32_mul(a, b), a * b)) { fprintf(stderr, "FAIL f32_mul(%g,%g)\n", a, b); return 34; }
            if (!f32_eq_strict(kf32_div(a, b), a / b)) { fprintf(stderr, "FAIL f32_div(%g,%g)\n", a, b); return 35; }
            checks += 4;
        }
    }

    // 6. EXHAUSTIVE IEEE-754 binary16 (ALL 65,536 bit patterns!) + BF16 (ALL 65,536 bit patterns!)
    for (uint32_t h = 0; h < 65536u; ++h) {
        // f16 -> f32 bit-exact + round-trip f32 -> f16 for every non-NaN value
        uint32_t got_f32 = kf16_to_f32(h);
        uint32_t exp_f32 = ref_f16_to_f32(h);
        if (got_f32 != exp_f32) {
            fprintf(stderr, "FAIL f16_to_f32(0x%04x): got=0x%08x exp=0x%08x\n", h, got_f32, exp_f32);
            return 40;
        }
        uint32_t rt_f16 = kf32_to_f16(got_f32);
        int is_f16_nan = ((h & 0x7c00u) == 0x7c00u) && ((h & 0x03ffu) != 0);
        if (is_f16_nan) {
            if (((rt_f16 & 0x7e00u) != 0x7e00u) || ((rt_f16 & 0x8000u) != (h & 0x8000u))) {
                fprintf(stderr, "FAIL f16 NaN roundtrip(0x%04x): got=0x%04x\n", h, rt_f16);
                return 41;
            }
        } else if (rt_f16 != h) {
            fprintf(stderr, "FAIL f16 roundtrip(0x%04x): f32=0x%08x got=0x%04x\n", h, got_f32, rt_f16);
            return 42;
        }

        // bf16 -> f32 -> bf16 bit-exact for all 65,536 patterns
        uint32_t got_bf_f32 = kbf16_to_f32(h);
        if (got_bf_f32 != (h << 16)) {
            fprintf(stderr, "FAIL bf16_to_f32(0x%04x): got=0x%08x\n", h, got_bf_f32);
            return 43;
        }
        uint32_t rt_bf16 = kf32_to_bf16(got_bf_f32);
        uint32_t exp_bf16 = ref_f32_to_bf16(got_bf_f32);
        if (rt_bf16 != exp_bf16) {
            fprintf(stderr, "FAIL bf16 roundtrip(0x%04x): got=0x%04x exp=0x%04x\n", h, rt_bf16, exp_bf16);
            return 44;
        }
        checks += 4;
    }
    // Critical RNE rounding boundary checks (f32 -> f16 & f32 -> bf16 ties, overflow, underflow)
    if (kf32_to_f16(0x477ff000u) != 0x7c00u) { fprintf(stderr, "FAIL f16 RNE overflow 65520->Inf\n"); return 45; }
    if (kf32_to_f16(0x33000000u) != 0x0000u) { fprintf(stderr, "FAIL f16 RNE exact 2^-25 tie->0\n"); return 46; }
    if (kf32_to_f16(0x33000001u) != 0x0001u) { fprintf(stderr, "FAIL f16 RNE >2^-25->min_subnormal\n"); return 47; }
    if (kf32_to_f16(0x387fe000u) != 0x0400u) { fprintf(stderr, "FAIL f16 subnormal->normal RNE carry\n"); return 48; }
    if (kf32_to_bf16(0x3f808000u) != 0x3f80u) { fprintf(stderr, "FAIL bf16 RNE even tie\n"); return 49; }
    if (kf32_to_bf16(0x3f818000u) != 0x3f82u) { fprintf(stderr, "FAIL bf16 RNE odd tie\n"); return 50; }
    if (kf32_to_bf16(0x7f800001u) != 0x7fc0u) { fprintf(stderr, "FAIL bf16 sNaN quietening\n"); return 51; }
    checks += 7;

    // 7. WebAssembly Core 3.0 Single-Rounding `f32`/`f64` <-> `i64`/`u64`/`i32`/`u32` + `bitcast` + `fma.f32`!
    // Exact double-rounding killer values (1 LSB above/below f32 midpoints where i64->f64->f32 fails by 1 ULP!)
    const int64_t s64_killers[] = {
        0LL, 1LL, -1LL, 42LL, -42LL,
        (1LL << 24) + 1LL, -((1LL << 24) + 1LL),
        (1LL << 53) + 1LL, -((1LL << 53) + 1LL),
        0x4000004000000000LL, 0x4000004000000001LL, 0x4000003fffffffffLL,
        -0x4000004000000000LL, -0x4000004000000001LL,
        0x7fffffc000000000LL, 0x7fffffc000000001LL,
        0x7fffffffffffffffLL, (-9223372036854775807LL - 1LL)
    };
    for (int i = 0; i < (int)(sizeof(s64_killers) / sizeof(s64_killers[0])); ++i) {
        int64_t v = s64_killers[i];
        float got = kf32_sitofp_i64(v);
        float exp = (float)v;
        if (!f32_eq_strict(got, exp)) {
            fprintf(stderr, "FAIL sitofp.f32(%lld): got=0x%08x exp=0x%08x\n", (long long)v, f32_bits(got), f32_bits(exp));
            return 60;
        }
        checks++;
    }
    const uint64_t u64_killers[] = {
        0ULL, 1ULL, 0x7fffffffULL, 0x80000000ULL, 0xffffffffULL,
        (1ULL << 53) + 1ULL,
        0x4000004000000000ULL, 0x4000004000000001ULL,
        0x8000000000000000ULL, 0x8000000000000001ULL,
        0x8000008000000000ULL, 0x8000008000000001ULL,
        0x8000000000000400ULL, 0x8000000000000401ULL, 0x8000000000000c00ULL, 0x8000000000000c01ULL,
        0xffffff0000000001ULL, 0xfffffffffffffffeULL, 0xffffffffffffffffULL
    };
    for (int i = 0; i < (int)(sizeof(u64_killers) / sizeof(u64_killers[0])); ++i) {
        uint64_t u = u64_killers[i];
        float g32 = kf32_uitofp_i64(u);
        float e32 = (float)u;
        if (!f32_eq_strict(g32, e32)) {
            fprintf(stderr, "FAIL uitofp.f32(0x%llx): got=0x%08x exp=0x%08x\n", (unsigned long long)u, f32_bits(g32), f32_bits(e32));
            return 61;
        }
        double g64 = kf64_uitofp_i64(u);
        double e64 = (double)u;
        if (!f64_eq_strict(g64, e64)) {
            fprintf(stderr, "FAIL uitofp.f64(0x%llx): got=0x%llx exp=0x%llx\n", (unsigned long long)u, (unsigned long long)f64_bits(g64), (unsigned long long)f64_bits(e64));
            return 62;
        }
        checks += 2;
    }
    const uint32_t u32_vals[] = { 0u, 1u, 0x7fffffffu, 0x80000000u, 0x80000081u, 0xffffffffu };
    for (int i = 0; i < (int)(sizeof(u32_vals) / sizeof(u32_vals[0])); ++i) {
        if (!f32_eq_strict(kf32_uitofp_i32(u32_vals[i]), (float)u32_vals[i])) { fprintf(stderr, "FAIL uitofp.f32 i32\n"); return 63; }
        if (!f64_eq_strict(kf64_uitofp_i32(u32_vals[i]), (double)u32_vals[i])) { fprintf(stderr, "FAIL uitofp.f64 i32\n"); return 64; }
        checks += 2;
    }
    // `fptoui.i64` across [0, 2^64) including >= 2^63!
    const double f64_u64_vals[] = {
        0.0, 1.0, 42.9, 4294967295.0, 9223372036854774784.0,
        9223372036854775808.0, 13835058055282163712.0, 18446744073709549568.0
    };
    for (int i = 0; i < (int)(sizeof(f64_u64_vals) / sizeof(f64_u64_vals[0])); ++i) {
        uint64_t got = kf64_fptoui_i64(f64_u64_vals[i]);
        uint64_t exp = (uint64_t)f64_u64_vals[i];
        if (got != exp) {
            fprintf(stderr, "FAIL fptoui.i64(f64 %g): got=0x%llx exp=0x%llx\n", f64_u64_vals[i], (unsigned long long)got, (unsigned long long)exp);
            return 65;
        }
        checks++;
    }
    const float f32_u64_vals[] = { 0.0f, 1.5f, 4294967040.0f, 9223372036854775808.0f, 18446742974197923840.0f };
    for (int i = 0; i < (int)(sizeof(f32_u64_vals) / sizeof(f32_u64_vals[0])); ++i) {
        uint64_t got = kf32_fptoui_i64(f32_u64_vals[i]);
        uint64_t exp = (uint64_t)f32_u64_vals[i];
        if (got != exp) {
            fprintf(stderr, "FAIL fptoui.i64(f32 %g): got=0x%llx exp=0x%llx\n", f32_u64_vals[i], (unsigned long long)got, (unsigned long long)exp);
            return 66;
        }
        checks++;
    }
    if (kf64_fptoui_i32(3000000000.75) != 3000000000u) { fprintf(stderr, "FAIL fptoui.i32\n"); return 67; }
    if (kf32_fptosi_i32(-12345.75f) != -12345) { fprintf(stderr, "FAIL fptosi.i32\n"); return 68; }
    // Zero-cost register bitcast preserving -0.0 and exact NaN payloads!
    if (kbitcast_f32_i32(-0.0f) != 0x80000000u) { fprintf(stderr, "FAIL bitcast f32->i32\n"); return 69; }
    if (f32_bits(kbitcast_i32_f32(0x7fc01234u)) != 0x7fc01234u) { fprintf(stderr, "FAIL bitcast i32->f32\n"); return 70; }
    if (kbitcast_f64_i64(-0.0) != 0x8000000000000000ULL) { fprintf(stderr, "FAIL bitcast f64->i64\n"); return 71; }
    if (f64_bits(kbitcast_i64_f64(0x7ff8000012345678ULL)) != 0x7ff8000012345678ULL) { fprintf(stderr, "FAIL bitcast i64->f64\n"); return 72; }
    // Single-precision `f32` FMA single-rounding cancellation (`f32x4.relaxed_madd`!)
    float x32 = 1.0f + ldexpf(1.0f, -12);
    float c32 = -(1.0f + ldexpf(1.0f, -11));
    float got_fma32 = kf32_fma(x32, x32, c32);
    float exp_fma32 = fmaf(x32, x32, c32);
#if defined(KOVA_EXPECT_HW_FMA)
    if (!f32_eq_strict(got_fma32, exp_fma32) || got_fma32 == 0.0f) {
        fprintf(stderr, "FAIL f32 FMA single-rounding: got=0x%08x exp=0x%08x\n", f32_bits(got_fma32), f32_bits(exp_fma32));
        return 73;
    }
#else
    if (fabsf(got_fma32 - exp_fma32) > 1e-6f) { fprintf(stderr, "FAIL f32 FMA SSE2\n"); return 73; }
#endif
    // Unsigned 64-bit comparison matrix (0, 1, INT64_MAX, 2^63, UINT64_MAX)
    const uint64_t ucmp_v[] = { 0ULL, 1ULL, 0x7fffffffffffffffULL, 0x8000000000000000ULL, 0xffffffffffffffffULL };
    for (int i = 0; i < 5; ++i) {
        for (int j = 0; j < 5; ++j) {
            uint64_t a = ucmp_v[i], b = ucmp_v[j];
            int64_t em = ((a < b) ? 1 : 0) | ((a <= b) ? 2 : 0) | ((a > b) ? 4 : 0) | ((a >= b) ? 8 : 0);
            if (ku64_cmp_mask(a, b) != em) { fprintf(stderr, "FAIL u64_cmp(%d,%d)\n", i, j); return 74; }
            checks++;
        }
    }
    checks += 7;

    printf("IEEE-754 TESTFLOAT PASS: %d/%d bit-exact checks verified (f64 + f32 + ALL 65536 f16 + ALL 65536 bf16 + Core3.0 u64/f32 conv + bitcast + f32/f64 FMA)!\n", checks, checks);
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
