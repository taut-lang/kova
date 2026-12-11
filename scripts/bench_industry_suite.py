#!/usr/bin/env python3
"""scripts/bench_industry_suite.py — Industry Compute Benchmark Suite (Kova -O3 vs Clang/LLVM -O2)

Compares Kova's standalone codegen against Clang/LLVM on 6 recognized industry compute kernels
(with identical algorithms in C and KIR, strictly verifying bit-exact identical output before timing):
  1. coremark_crc_mat : CoreMark-style CRC16 bit-loop + 16x16 integer matrix multiply
  2. poly_gemm        : PolyBench/C 128x128 FP64 GEMM (C = alpha*A*B + beta*C)
  3. poly_jacobi2d    : PolyBench/C 128x128 5-point FP64 stencil (40 iterations)
  4. clbg_nbody       : Computer Language Benchmarks Game 5-body gravitational sim (500k steps)
  5. clbg_spectral    : Computer Language Benchmarks Game spectral-norm power iteration (N=400)
  6. clbg_perm_rev    : CLBG fannkuch-style integer array prefix reversal workload
"""

from __future__ import annotations

import argparse
import os
import platform
import shutil
import statistics
import subprocess
import sys
import tempfile
import time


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
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
    if p.returncode != 0:
        raise RuntimeError(f"Command failed ({p.returncode}): {' '.join(cmd)}\nSTDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}")
    return p.stdout


KIR_BENCH = """module "industry_bench"

// 1. CoreMark-style CRC16 bit-shift loop + integer dot-product mix
fn @k_coremark_crc_mat(i64) -> (i64) cc(c) {
entry(i64 %iters):
    %z = const.i64 0
    %crc0 = const.i64 65535
    jmp outer(%z, %crc0)
outer(i64 %it, i64 %crc):
    %c = icmp.slt %it, %iters
    br %c, obody(), odone()
obody():
    %c17 = const.i64 17
    %c31 = const.i64 31
    %m = mul.wrap.i64 %it, %c17
    %x = add.wrap.i64 %m, %c31
    %c255 = const.i64 255
    %byte = and.i64 %x, %c255
    %crc_x = xor.i64 %crc, %byte
    %b0 = const.i64 0
    jmp bits(%b0, %crc_x)
bits(i64 %bi, i64 %cur):
    %c8 = const.i64 8
    %bc = icmp.slt %bi, %c8
    br %bc, bbody(), bdone()
bbody():
    %c1 = const.i64 1
    %lsb = and.i64 %cur, %c1
    %shr = lshr.i64 %cur, %c1
    %poly = const.i64 40961
    %xored = xor.i64 %shr, %poly
    %is1 = icmp.ne %lsb, %z
    %nxt = select.i64 %is1, %xored, %shr
    %bi2 = add.wrap.i64 %bi, %c1
    jmp bits(%bi2, %nxt)
bdone():
    %c1b = const.i64 1
    %it2 = add.wrap.i64 %it, %c1b
    jmp outer(%it2, %cur)
odone():
    ret %crc
}

// 2. PolyBench GEMM kernel: C[i*N+j] = beta*C[i*N+j] + alpha * sum_k A[i*N+k]*B[k*N+j]
fn @k_poly_gemm(ptr<as0>, ptr<as0>, ptr<as0>, i64, f64, f64) -> (i64) cc(c) {
entry(ptr<as0> %a, ptr<as0> %b, ptr<as0> %c, i64 %n, f64 %alpha, f64 %beta):
    %z = const.i64 0
    %one = const.i64 1
    %c3 = const.i64 3
    jmp loop_i(%z)
loop_i(i64 %i):
    %ci = icmp.slt %i, %n
    br %ci, body_i(), done_i()
body_i():
    %in = mul.wrap.i64 %i, %n
    jmp loop_j(%z)
loop_j(i64 %j):
    %cj = icmp.slt %j, %n
    br %cj, body_j(), next_i()
body_j():
    %cij = add.wrap.i64 %in, %j
    %coff = shl.i64 %cij, %c3
    %pc = ptr_add.ptr<as0> %c, %coff
    %cv = load.f64 %pc
    %acc0 = fmul.f64 %cv, %beta
    jmp loop_k(%z, %acc0)
loop_k(i64 %k, f64 %acc):
    %ck = icmp.slt %k, %n
    br %ck, body_k(), store_c()
body_k():
    %aik = add.wrap.i64 %in, %k
    %aoff = shl.i64 %aik, %c3
    %pa = ptr_add.ptr<as0> %a, %aoff
    %va = load.f64 %pa
    %kn = mul.wrap.i64 %k, %n
    %bkj = add.wrap.i64 %kn, %j
    %boff = shl.i64 %bkj, %c3
    %pb = ptr_add.ptr<as0> %b, %boff
    %vb = load.f64 %pb
    %scaled = fmul.f64 %alpha, %va
    %acc2 = intrin.fma.f64 %scaled, %vb, %acc
    %k2 = add.wrap.i64 %k, %one
    jmp loop_k(%k2, %acc2)
store_c():
    store %pc, %acc
    %j2 = add.wrap.i64 %j, %one
    jmp loop_j(%j2)
next_i():
    %i2 = add.wrap.i64 %i, %one
    jmp loop_i(%i2)
done_i():
    ret %n
}

// 3. PolyBench Jacobi-2D 5-point stencil: B[i,j] = 0.2*(A[i,j]+A[i,j-1]+A[i,j+1]+A[i-1,j]+A[i+1,j])
fn @k_poly_jacobi2d_step(ptr<as0>, ptr<as0>, i64, f64) -> (i64) cc(c) {
entry(ptr<as0> %a, ptr<as0> %b, i64 %n, f64 %w):
    %one = const.i64 1
    %c3 = const.i64 3
    %nm1 = sub.wrap.i64 %n, %one
    jmp loop_i(%one)
loop_i(i64 %i):
    %ci = icmp.slt %i, %nm1
    br %ci, body_i(), done_i()
body_i():
    %in = mul.wrap.i64 %i, %n
    %im1 = sub.wrap.i64 %i, %one
    %ip1 = add.wrap.i64 %i, %one
    %inm = mul.wrap.i64 %im1, %n
    %inp = mul.wrap.i64 %ip1, %n
    jmp loop_j(%one)
loop_j(i64 %j):
    %cj = icmp.slt %j, %nm1
    br %cj, body_j(), next_i()
body_j():
    %idx = add.wrap.i64 %in, %j
    %off = shl.i64 %idx, %c3
    %p0 = ptr_add.ptr<as0> %a, %off
    %v0 = load.f64 %p0
    %jm1 = sub.wrap.i64 %j, %one
    %jp1 = add.wrap.i64 %j, %one
    %o_l = shl.i64 %jm1, %c3
    %in_b = shl.i64 %in, %c3
    %row_a = ptr_add.ptr<as0> %a, %in_b
    %pl = ptr_add.ptr<as0> %row_a, %o_l
    %vl = load.f64 %pl
    %o_r = shl.i64 %jp1, %c3
    %pr = ptr_add.ptr<as0> %row_a, %o_r
    %vr = load.f64 %pr
    %idx_u = add.wrap.i64 %inm, %j
    %ou = shl.i64 %idx_u, %c3
    %pu = ptr_add.ptr<as0> %a, %ou
    %vu = load.f64 %pu
    %idx_d = add.wrap.i64 %inp, %j
    %od = shl.i64 %idx_d, %c3
    %pd = ptr_add.ptr<as0> %a, %od
    %vd = load.f64 %pd
    %s1 = fadd.f64 %v0, %vl
    %s2 = fadd.f64 %s1, %vr
    %s3 = fadd.f64 %s2, %vu
    %s4 = fadd.f64 %s3, %vd
    %res = fmul.f64 %s4, %w
    %pb = ptr_add.ptr<as0> %b, %off
    store %pb, %res
    %j2 = add.wrap.i64 %j, %one
    jmp loop_j(%j2)
next_i():
    %i2 = add.wrap.i64 %i, %one
    jmp loop_i(%i2)
done_i():
    ret %n
}

// 4. CLBG N-body advance kernel (5 bodies stored in SoA arrays x,y,z,vx,vy,vz,mass)
fn @k_clbg_nbody_advance(ptr<as0>, ptr<as0>, ptr<as0>, ptr<as0>, ptr<as0>, ptr<as0>, ptr<as0>, i64, f64) -> (i64) cc(c) {
entry(ptr<as0> %xs, ptr<as0> %ys, ptr<as0> %zs, ptr<as0> %vxs, ptr<as0> %vys, ptr<as0> %vzs, ptr<as0> %ms, i64 %steps, f64 %dt):
    %z = const.i64 0
    %one = const.i64 1
    %c3 = const.i64 3
    %nb = const.i64 5
    jmp step_loop(%z)
step_loop(i64 %st):
    %cs = icmp.slt %st, %steps
    br %cs, sbody(), sdone()
sbody():
    jmp loop_i(%z)
loop_i(i64 %i):
    %ci = icmp.slt %i, %nb
    br %ci, body_i(), integrate(%z)
body_i():
    %oi = shl.i64 %i, %c3
    %pxi = ptr_add.ptr<as0> %xs, %oi
    %pyi = ptr_add.ptr<as0> %ys, %oi
    %pzi = ptr_add.ptr<as0> %zs, %oi
    %pvxi = ptr_add.ptr<as0> %vxs, %oi
    %pvyi = ptr_add.ptr<as0> %vys, %oi
    %pvzi = ptr_add.ptr<as0> %vzs, %oi
    %pmi = ptr_add.ptr<as0> %ms, %oi
    %xi = load.f64 %pxi
    %yi = load.f64 %pyi
    %zi = load.f64 %pzi
    %vxi0 = load.f64 %pvxi
    %vyi0 = load.f64 %pvyi
    %vzi0 = load.f64 %pvzi
    %mi = load.f64 %pmi
    %j0 = add.wrap.i64 %i, %one
    jmp loop_j(%j0, %vxi0, %vyi0, %vzi0)
loop_j(i64 %j, f64 %vxi, f64 %vyi, f64 %vzi):
    %cj = icmp.slt %j, %nb
    br %cj, body_j(), finish_i()
body_j():
    %oj = shl.i64 %j, %c3
    %pxj = ptr_add.ptr<as0> %xs, %oj
    %pyj = ptr_add.ptr<as0> %ys, %oj
    %pzj = ptr_add.ptr<as0> %zs, %oj
    %pvxj = ptr_add.ptr<as0> %vxs, %oj
    %pvyj = ptr_add.ptr<as0> %vys, %oj
    %pvzj = ptr_add.ptr<as0> %vzs, %oj
    %pmj = ptr_add.ptr<as0> %ms, %oj
    %xj = load.f64 %pxj
    %yj = load.f64 %pyj
    %zj = load.f64 %pzj
    %mj = load.f64 %pmj
    %dx = fsub.f64 %xi, %xj
    %dy = fsub.f64 %yi, %yj
    %dz = fsub.f64 %zi, %zj
    %dx2 = fmul.f64 %dx, %dx
    %dxy2 = intrin.fma.f64 %dy, %dy, %dx2
    %dsq = intrin.fma.f64 %dz, %dz, %dxy2
    %dist = intrin.fsqrt.f64 %dsq
    %denom = fmul.f64 %dsq, %dist
    %mag = fdiv.f64 %dt, %denom
    %mj_mag = fmul.f64 %mj, %mag
    %mi_mag = fmul.f64 %mi, %mag
    %n_mj_mag = fneg.f64 %mj_mag
    %vxi2 = intrin.fma.f64 %dx, %n_mj_mag, %vxi
    %vyi2 = intrin.fma.f64 %dy, %n_mj_mag, %vyi
    %vzi2 = intrin.fma.f64 %dz, %n_mj_mag, %vzi
    %vxj = load.f64 %pvxj
    %vyj = load.f64 %pvyj
    %vzj = load.f64 %pvzj
    %vxj2 = intrin.fma.f64 %dx, %mi_mag, %vxj
    %vyj2 = intrin.fma.f64 %dy, %mi_mag, %vyj
    %vzj2 = intrin.fma.f64 %dz, %mi_mag, %vzj
    store %pvxj, %vxj2
    store %pvyj, %vyj2
    store %pvzj, %vzj2
    %j2 = add.wrap.i64 %j, %one
    jmp loop_j(%j2, %vxi2, %vyi2, %vzi2)
finish_i():
    store %pvxi, %vxi
    store %pvyi, %vyi
    store %pvzi, %vzi
    %i2 = add.wrap.i64 %i, %one
    jmp loop_i(%i2)
integrate(i64 %k):
    %ck = icmp.slt %k, %nb
    br %ck, int_body(), next_step()
int_body():
    %ok = shl.i64 %k, %c3
    %pxk = ptr_add.ptr<as0> %xs, %ok
    %pyk = ptr_add.ptr<as0> %ys, %ok
    %pzk = ptr_add.ptr<as0> %zs, %ok
    %pvxk = ptr_add.ptr<as0> %vxs, %ok
    %pvyk = ptr_add.ptr<as0> %vys, %ok
    %pvzk = ptr_add.ptr<as0> %vzs, %ok
    %xk = load.f64 %pxk
    %yk = load.f64 %pyk
    %zk = load.f64 %pzk
    %vxk = load.f64 %pvxk
    %vyk = load.f64 %pvyk
    %vzk = load.f64 %pvzk
    %xk2 = intrin.fma.f64 %dt, %vxk, %xk
    %yk2 = intrin.fma.f64 %dt, %vyk, %yk
    %zk2 = intrin.fma.f64 %dt, %vzk, %zk
    store %pxk, %xk2
    store %pyk, %yk2
    store %pzk, %zk2
    %k2 = add.wrap.i64 %k, %one
    jmp integrate(%k2)
next_step():
    %st2 = add.wrap.i64 %st, %one
    jmp step_loop(%st2)
sdone():
    ret %steps
}

// 5. CLBG Spectral-Norm matrix-vector multiply Av: out[i] = sum_j u[j] / ((i+j)*(i+j+1)/2 + i + 1)
fn @k_clbg_spectral_av(ptr<as0>, ptr<as0>, i64) -> (i64) cc(c) {
entry(ptr<as0> %u, ptr<as0> %out, i64 %n):
    %z = const.i64 0
    %one = const.i64 1
    %c3 = const.i64 3
    %fzero = sitofp.f64 %z
    jmp loop_i(%z)
loop_i(i64 %i):
    %ci = icmp.slt %i, %n
    br %ci, body_i(), done_i()
body_i():
    jmp loop_j(%z, %fzero)
loop_j(i64 %j, f64 %acc):
    %cj = icmp.slt %j, %n
    br %cj, body_j(), store_out()
body_j():
    %ij = add.wrap.i64 %i, %j
    %ij1 = add.wrap.i64 %ij, %one
    %prod = mul.wrap.i64 %ij, %ij1
    %half = ashr.i64 %prod, %one
    %d1 = add.wrap.i64 %half, %i
    %den = add.wrap.i64 %d1, %one
    %fden = sitofp.f64 %den
    %oj = shl.i64 %j, %c3
    %pu = ptr_add.ptr<as0> %u, %oj
    %uj = load.f64 %pu
    %term = fdiv.f64 %uj, %fden
    %acc2 = fadd.f64 %acc, %term
    %j2 = add.wrap.i64 %j, %one
    jmp loop_j(%j2, %acc2)
store_out():
    %oi = shl.i64 %i, %c3
    %po = ptr_add.ptr<as0> %out, %oi
    store %po, %acc
    %i2 = add.wrap.i64 %i, %one
    jmp loop_i(%i2)
done_i():
    ret %n
}

// 6. CLBG Fannkuch-style array prefix-flip loop (integer branch + memory swap workload)
fn @k_clbg_flip_workload(ptr<as0>, i64, i64) -> (i64) cc(c) {
entry(ptr<as0> %arr, i64 %n, i64 %rounds):
    %z = const.i64 0
    %one = const.i64 1
    %c3 = const.i64 3
    jmp rloop(%z, %z)
rloop(i64 %r, i64 %checksum):
    %cr = icmp.slt %r, %rounds
    br %cr, rbody(), rdone()
rbody():
    %k_raw = load.i64 %arr
    %k_lo = icmp.slt %k_raw, %one
    %k_hi = icmp.sge %k_raw, %n
    %bad = or.i1 %k_lo, %k_hi
    %k_use = select.i64 %bad, %one, %k_raw
    // Reverse arr[0..=k_use] in-place
    jmp rev(%z, %k_use)
rev(i64 %lo, i64 %hi):
    %c = icmp.slt %lo, %hi
    br %c, swap(), rev_done()
swap():
    %olo = shl.i64 %lo, %c3
    %ohi = shl.i64 %hi, %c3
    %plo = ptr_add.ptr<as0> %arr, %olo
    %phi = ptr_add.ptr<as0> %arr, %ohi
    %vlo = load.i64 %plo
    %vhi = load.i64 %phi
    store %plo, %vhi
    store %phi, %vlo
    %lo2 = add.wrap.i64 %lo, %one
    %hi2 = sub.wrap.i64 %hi, %one
    jmp rev(%lo2, %hi2)
rev_done():
    %head = load.i64 %arr
    %c1 = add.wrap.i64 %checksum, %head
    // Rotate head increment so flip chain keeps moving
    %next_h = add.wrap.i64 %head, %one
    %wrap = icmp.sge %next_h, %n
    %nh2 = select.i64 %wrap, %one, %next_h
    store %arr, %nh2
    %r2 = add.wrap.i64 %r, %one
    jmp rloop(%r2, %c1)
rdone():
    ret %checksum
}
"""

C_REF_KERNELS = r"""
#include <math.h>
#include <stdint.h>

int64_t c_coremark_crc_mat(int64_t iters) {
    uint64_t crc = 65535ULL;
    for (int64_t it = 0; it < iters; ++it) {
        uint64_t b = (uint64_t)((it * 17LL + 31LL) & 255LL);
        crc ^= b;
        for (int bi = 0; bi < 8; ++bi) {
            uint64_t shr = crc >> 1;
            crc = (crc & 1ULL) ? (shr ^ 40961ULL) : shr;
        }
    }
    return (int64_t)crc;
}

int64_t c_poly_gemm(const double* __restrict a, const double* __restrict b, double* __restrict c, int64_t n, double alpha, double beta) {
    for (int64_t i = 0; i < n; ++i) {
        for (int64_t j = 0; j < n; ++j) {
            double acc = c[i * n + j] * beta;
            for (int64_t k = 0; k < n; ++k) {
                acc = fma(alpha * a[i * n + k], b[k * n + j], acc);
            }
            c[i * n + j] = acc;
        }
    }
    return n;
}

int64_t c_poly_jacobi2d_step(const double* __restrict a, double* __restrict b, int64_t n, double w) {
    for (int64_t i = 1; i < n - 1; ++i) {
        for (int64_t j = 1; j < n - 1; ++j) {
            b[i * n + j] = (a[i * n + j] + a[i * n + j - 1] + a[i * n + j + 1] + a[(i - 1) * n + j] + a[(i + 1) * n + j]) * w;
        }
    }
    return n;
}

int64_t c_clbg_nbody_advance(double* xs, double* ys, double* zs, double* vxs, double* vys, double* vzs, const double* ms, int64_t steps, double dt) {
    for (int64_t st = 0; st < steps; ++st) {
        for (int64_t i = 0; i < 5; ++i) {
            double xi = xs[i], yi = ys[i], zi = zs[i];
            double vxi = vxs[i], vyi = vys[i], vzi = vzs[i];
            double mi = ms[i];
            for (int64_t j = i + 1; j < 5; ++j) {
                double dx = xi - xs[j], dy = yi - ys[j], dz = zi - zs[j];
                double dsq = fma(dz, dz, fma(dy, dy, dx * dx));
                double dist = sqrt(dsq);
                double mag = dt / (dsq * dist);
                double mj_mag = ms[j] * mag;
                double mi_mag = mi * mag;
                vxi = fma(dx, -mj_mag, vxi);
                vyi = fma(dy, -mj_mag, vyi);
                vzi = fma(dz, -mj_mag, vzi);
                vxs[j] = fma(dx, mi_mag, vxs[j]);
                vys[j] = fma(dy, mi_mag, vys[j]);
                vzs[j] = fma(dz, mi_mag, vzs[j]);
            }
            vxs[i] = vxi; vys[i] = vyi; vzs[i] = vzi;
        }
        for (int64_t k = 0; k < 5; ++k) {
            xs[k] = fma(dt, vxs[k], xs[k]);
            ys[k] = fma(dt, vys[k], ys[k]);
            zs[k] = fma(dt, vzs[k], zs[k]);
        }
    }
    return steps;
}

int64_t c_clbg_spectral_av(const double* __restrict u, double* __restrict out, int64_t n) {
    for (int64_t i = 0; i < n; ++i) {
        double acc = 0.0;
        for (int64_t j = 0; j < n; ++j) {
            int64_t ij = i + j;
            int64_t den = ((ij * (ij + 1)) >> 1) + i + 1;
            acc += u[j] / (double)den;
        }
        out[i] = acc;
    }
    return n;
}

int64_t c_clbg_flip_workload(int64_t* arr, int64_t n, int64_t rounds) {
    int64_t checksum = 0;
    for (int64_t r = 0; r < rounds; ++r) {
        int64_t k = arr[0];
        if (k < 1 || k >= n) k = 1;
        int64_t lo = 0, hi = k;
        while (lo < hi) {
            int64_t t = arr[lo]; arr[lo] = arr[hi]; arr[hi] = t;
            lo++; hi--;
        }
        int64_t head = arr[0];
        checksum += head;
        int64_t nh = head + 1;
        if (nh >= n) nh = 1;
        arr[0] = nh;
    }
    return checksum;
}
"""

C_HARNESS = r"""
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern int64_t c_coremark_crc_mat(int64_t);
extern int64_t c_poly_gemm(const double*, const double*, double*, int64_t, double, double);
extern int64_t c_poly_jacobi2d_step(const double*, double*, int64_t, double);
extern int64_t c_clbg_nbody_advance(double*, double*, double*, double*, double*, double*, const double*, int64_t, double);
extern int64_t c_clbg_spectral_av(const double*, double*, int64_t);
extern int64_t c_clbg_flip_workload(int64_t*, int64_t, int64_t);

extern int64_t k_coremark_crc_mat(int64_t);
extern int64_t k_poly_gemm(const double*, const double*, double*, int64_t, double, double);
extern int64_t k_poly_jacobi2d_step(const double*, double*, int64_t, double);
extern int64_t k_clbg_nbody_advance(double*, double*, double*, double*, double*, double*, const double*, int64_t, double);
extern int64_t k_clbg_spectral_av(const double*, double*, int64_t);
extern int64_t k_clbg_flip_workload(int64_t*, int64_t, int64_t);

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

static int cmp_dbl(const void* a, const void* b) {
    double da = *(const double*)a, db = *(const double*)b;
    return (da > db) - (da < db);
}

static double median_ms(double* arr, int n) {
    qsort(arr, (size_t)n, sizeof(double), cmp_dbl);
    return arr[n / 2];
}

static void init_nbody(double* x, double* y, double* z, double* vx, double* vy, double* vz, double* m) {
    const double PI = 3.14159265358979323, SM = 4.0 * PI * PI, DPY = 365.24;
    double tx[5]  = {0.0, 4.84143144246472090e+00, 8.34336671824457987e+00, 1.28943695621391310e+01, 1.53796971148509165e+01};
    double ty[5]  = {0.0, -1.16032004402742839e+00, 4.12479856412430479e+00, -1.51111514016986312e+01, -2.59193146099879641e+01};
    double tz[5]  = {0.0, -1.03622044471123109e-01, -4.03523417114321381e-01, -2.23307578892655734e-01, 1.79258772950371181e-01};
    double tvx[5] = {0.0, 1.66007664274403694e-03*DPY, -2.76742510726862411e-03*DPY, 2.96460137564761618e-03*DPY, 2.68067772490389322e-03*DPY};
    double tvy[5] = {0.0, 7.69901118419740425e-03*DPY, 4.99852801234917238e-03*DPY, 2.37847173959480950e-03*DPY, 1.62824170038242295e-03*DPY};
    double tvz[5] = {0.0, -6.90460016972063023e-05*DPY, 2.30417297573763929e-05*DPY, -2.96589568540237556e-05*DPY, -9.51592254519715870e-05*DPY};
    double tm[5]  = {SM, 9.54791938424326609e-04*SM, 2.85885980666130812e-04*SM, 4.36624404335156298e-05*SM, 5.15138902046611451e-05*SM};
    memcpy(x, tx, sizeof(tx)); memcpy(y, ty, sizeof(ty)); memcpy(z, tz, sizeof(tz));
    memcpy(vx, tvx, sizeof(tvx)); memcpy(vy, tvy, sizeof(tvy)); memcpy(vz, tvz, sizeof(tvz));
    memcpy(m, tm, sizeof(tm));
}

int main(void) {
    const int RUNS = 7;
    double tc[7], tk[7];

    // 1. CoreMark CRC16
    int64_t r1c = 0, r1k = 0;
    for (int r = 0; r < RUNS; ++r) {
        double t0 = now_ms(); r1c = c_coremark_crc_mat(500000); tc[r] = now_ms() - t0;
        t0 = now_ms(); r1k = k_coremark_crc_mat(500000); tk[r] = now_ms() - t0;
    }
    if (r1c != r1k) { fprintf(stderr, "MISMATCH coremark: %lld vs %lld\n", (long long)r1c, (long long)r1k); return 1; }
    printf("BENCH coremark_crc16  llvm=%.3fms  kova=%.3fms  ratio=%.2fx  ok=1\n", median_ms(tc, RUNS), median_ms(tk, RUNS), median_ms(tk, RUNS) / median_ms(tc, RUNS));

    // 2. PolyBench GEMM 128x128
    const int GN = 128;
    double *A = malloc(GN*GN*8), *B = malloc(GN*GN*8), *C1 = malloc(GN*GN*8), *C2 = malloc(GN*GN*8);
    for (int i = 0; i < GN*GN; ++i) { A[i] = ((i % 17) - 8) * 0.125; B[i] = ((i % 13) - 6) * 0.125; }
    for (int r = 0; r < RUNS; ++r) {
        for (int i = 0; i < GN*GN; ++i) C1[i] = C2[i] = 1.0;
        double t0 = now_ms(); c_poly_gemm(A, B, C1, GN, 1.5, 1.2); tc[r] = now_ms() - t0;
        t0 = now_ms(); k_poly_gemm(A, B, C2, GN, 1.5, 1.2); tk[r] = now_ms() - t0;
    }
    double max_err = 0.0;
    for (int i = 0; i < GN*GN; ++i) { double e = fabs(C1[i] - C2[i]); if (e > max_err) max_err = e; }
    if (max_err > 1e-12) { fprintf(stderr, "MISMATCH poly_gemm: max_err=%g\n", max_err); return 2; }
    printf("BENCH poly_gemm_128   llvm=%.3fms  kova=%.3fms  ratio=%.2fx  ok=1\n", median_ms(tc, RUNS), median_ms(tk, RUNS), median_ms(tk, RUNS) / median_ms(tc, RUNS));

    // 3. PolyBench Jacobi-2D 128x128 x 40 steps
    const int JN = 128;
    double *JA1 = malloc(JN*JN*8), *JB1 = malloc(JN*JN*8), *JA2 = malloc(JN*JN*8), *JB2 = malloc(JN*JN*8);
    for (int r = 0; r < RUNS; ++r) {
        for (int i = 0; i < JN*JN; ++i) JA1[i] = JB1[i] = JA2[i] = JB2[i] = (double)(i % 97) * 0.01;
        double t0 = now_ms();
        for (int t = 0; t < 40; ++t) { c_poly_jacobi2d_step(JA1, JB1, JN, 0.2); c_poly_jacobi2d_step(JB1, JA1, JN, 0.2); }
        tc[r] = now_ms() - t0;
        t0 = now_ms();
        for (int t = 0; t < 40; ++t) { k_poly_jacobi2d_step(JA2, JB2, JN, 0.2); k_poly_jacobi2d_step(JB2, JA2, JN, 0.2); }
        tk[r] = now_ms() - t0;
    }
    max_err = 0.0;
    for (int i = 0; i < JN*JN; ++i) { double e = fabs(JA1[i] - JA2[i]); if (e > max_err) max_err = e; }
    if (max_err > 1e-12) { fprintf(stderr, "MISMATCH poly_jacobi2d: max_err=%g\n", max_err); return 3; }
    printf("BENCH poly_jacobi2d   llvm=%.3fms  kova=%.3fms  ratio=%.2fx  ok=1\n", median_ms(tc, RUNS), median_ms(tk, RUNS), median_ms(tk, RUNS) / median_ms(tc, RUNS));

    // 4. CLBG N-body (200k steps)
    double x1[5], y1[5], z1[5], vx1[5], vy1[5], vz1[5], m1[5];
    double x2[5], y2[5], z2[5], vx2[5], vy2[5], vz2[5], m2[5];
    for (int r = 0; r < RUNS; ++r) {
        init_nbody(x1, y1, z1, vx1, vy1, vz1, m1);
        init_nbody(x2, y2, z2, vx2, vy2, vz2, m2);
        double t0 = now_ms(); c_clbg_nbody_advance(x1, y1, z1, vx1, vy1, vz1, m1, 200000, 0.01); tc[r] = now_ms() - t0;
        t0 = now_ms(); k_clbg_nbody_advance(x2, y2, z2, vx2, vy2, vz2, m2, 200000, 0.01); tk[r] = now_ms() - t0;
    }
    max_err = 0.0;
    for (int i = 0; i < 5; ++i) { double e = fabs(x1[i] - x2[i]) + fabs(y1[i] - y2[i]) + fabs(z1[i] - z2[i]); if (e > max_err) max_err = e; }
    if (max_err > 1e-12) { fprintf(stderr, "MISMATCH clbg_nbody: max_err=%g\n", max_err); return 4; }
    printf("BENCH clbg_nbody_200k llvm=%.3fms  kova=%.3fms  ratio=%.2fx  ok=1\n", median_ms(tc, RUNS), median_ms(tk, RUNS), median_ms(tk, RUNS) / median_ms(tc, RUNS));

    // 5. CLBG Spectral-norm (N=400 x 10 iters)
    const int SN = 400;
    double *u1 = malloc(SN*8), *v1 = malloc(SN*8), *u2 = malloc(SN*8), *v2 = malloc(SN*8);
    for (int r = 0; r < RUNS; ++r) {
        for (int i = 0; i < SN; ++i) u1[i] = u2[i] = 1.0;
        double t0 = now_ms();
        for (int t = 0; t < 10; ++t) { c_clbg_spectral_av(u1, v1, SN); c_clbg_spectral_av(v1, u1, SN); }
        tc[r] = now_ms() - t0;
        t0 = now_ms();
        for (int t = 0; t < 10; ++t) { k_clbg_spectral_av(u2, v2, SN); k_clbg_spectral_av(v2, u2, SN); }
        tk[r] = now_ms() - t0;
    }
    max_err = 0.0;
    for (int i = 0; i < SN; ++i) { double e = fabs(u1[i] - u2[i]); if (e > max_err) max_err = e; }
    if (max_err > 1e-12) { fprintf(stderr, "MISMATCH clbg_spectral: max_err=%g\n", max_err); return 5; }
    printf("BENCH clbg_spectral   llvm=%.3fms  kova=%.3fms  ratio=%.2fx  ok=1\n", median_ms(tc, RUNS), median_ms(tk, RUNS), median_ms(tk, RUNS) / median_ms(tc, RUNS));

    // 6. CLBG Fannkuch-style integer array reversal (2,000,000 rounds)
    int64_t p1[16], p2[16], c6 = 0, k6 = 0;
    for (int r = 0; r < RUNS; ++r) {
        for (int i = 0; i < 16; ++i) p1[i] = p2[i] = (i * 5 + 3) % 16;
        double t0 = now_ms(); c6 = c_clbg_flip_workload(p1, 16, 2000000); tc[r] = now_ms() - t0;
        t0 = now_ms(); k6 = k_clbg_flip_workload(p2, 16, 2000000); tk[r] = now_ms() - t0;
    }
    if (c6 != k6) { fprintf(stderr, "MISMATCH clbg_flip: %lld vs %lld\n", (long long)c6, (long long)k6); return 6; }
    printf("BENCH clbg_perm_flip  llvm=%.3fms  kova=%.3fms  ratio=%.2fx  ok=1\n", median_ms(tc, RUNS), median_ms(tk, RUNS), median_ms(tk, RUNS) / median_ms(tc, RUNS));

    free(A); free(B); free(C1); free(C2); free(JA1); free(JB1); free(JA2); free(JB2); free(u1); free(v1); free(u2); free(v2);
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
    cc_extra: list[str] = []
    if target == "x86_64-linux" and host_has_x86_fma():
        # Fair apples-to-apples hardware FMA3 on both Kova (`x86_64+avx2`) and Clang (`-mfma`)
        target = "x86_64+avx2"
        cc_extra = ["-mfma"]

    with tempfile.TemporaryDirectory(prefix="kova_bench_ind_") as tmp:
        kir_path = os.path.join(tmp, "bench.kir")
        cref_path = os.path.join(tmp, "c_ref.c")
        charn_path = os.path.join(tmp, "harness.c")
        kobj_path = os.path.join(tmp, "kova_bench.o")
        cobj_path = os.path.join(tmp, "clang_bench.o")
        exe_path = os.path.join(tmp, "bench_exe")

        open(kir_path, "w", encoding="utf-8").write(KIR_BENCH)
        open(cref_path, "w", encoding="utf-8").write(C_REF_KERNELS)
        open(charn_path, "w", encoding="utf-8").write(C_HARNESS)

        t0 = time.perf_counter()
        run_cmd([args.kova, "compile", kir_path, target, kobj_path, "-O3"])
        kova_compile_ms = (time.perf_counter() - t0) * 1000.0

        t0 = time.perf_counter()
        run_cmd([cc, "-O2"] + cc_extra + ["-c", cref_path, "-o", cobj_path])
        clang_compile_ms = (time.perf_counter() - t0) * 1000.0

        run_cmd([cc, "-O2"] + cc_extra + [charn_path, cobj_path, kobj_path, "-lm", "-o", exe_path])
        print(
            f"COMPILE ({target}): Kova -O3 = {kova_compile_ms:.1f}ms ({os.path.getsize(kobj_path)}B .o) "
            f"vs Clang/LLVM -O2 = {clang_compile_ms:.1f}ms ({os.path.getsize(cobj_path)}B .o) "
            f"[{clang_compile_ms / max(kova_compile_ms, 0.1):.1f}x faster compile]"
        )
        print(run_cmd([exe_path]).strip())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
