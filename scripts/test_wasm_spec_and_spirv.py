#!/usr/bin/env python3
"""scripts/test_wasm_spec_and_spirv.py — Wasm 2.0/3.0 Spec Runtime Suite (wasmtime + pure-Taut wasmvm) & GPU Validation

Verifies Kova's Ring-2 targets against real external runtimes AND the pure-Taut WasmVM closed loop:
  1. WebAssembly (`wasm32`, Wasm 2.0/3.0): Compiles 55+ Wasm Core + Wasm 2.0/3.0 edge-case functions
     (i64 arithmetic, INT64_MIN/MAX wrapping, bitwise/shifts, signed/unsigned div/rem, all icmp predicates,
     select, loops, recursion, linear memory load/store, full IEEE-754 f32/f64 arithmetic/fcmp/casts/bitcast/
     intrinsics, native Wasm 2.0 sign-extension `extend8_s/16_s/32_s`, Wasm 3.0 `return_call` (0x12) deep
     mutual tail-recursion, Wasm 2.0 SIMD128 `0xFD` (`v128` locals, load/store, i32x4/i64x2/f32x4/f64x2,
     bitselect, reductions), and bit-manipulation intrinsics) -> validates & executes EVERY function LIVE
     in BOTH `wasmtime` AND `/Users/lijie/source/taut-lang/wasmvm/bin/wasmvm` (when present)!
  2. GPU SPIR-V (`spirv`): Emits binary SPIR-V 1.3 compute shader, validates binary header
     (magic 0x07230203, version, bound, OpCapability/OpEntryPoint), and runs `spirv-val` if installed.
  3. Apple Metal (`msl`), WGSL, CUDA: Emits GPU shaders and compiles MSL LIVE via
     `xcrun -sdk macosx metal -c` when running on macOS!
"""

from __future__ import annotations

import argparse
import json
import os
import platform
import shutil
import struct
import subprocess
import sys
import tempfile


def run_cmd(cmd: list[str]) -> str:
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
    if p.returncode != 0:
        raise RuntimeError(f"Command failed ({p.returncode}): {' '.join(cmd)}\nSTDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}")
    return p.stdout


WASM_SPEC_KIR = """module "wasm_core_spec"

fn @w_add_wrap(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b):
    %r = add.wrap.i64 %a, %b
    ret %r
}

fn @w_sub_wrap(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b):
    %r = sub.wrap.i64 %a, %b
    ret %r
}

fn @w_mul_wrap(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b):
    %r = mul.wrap.i64 %a, %b
    ret %r
}

fn @w_sdiv(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b):
    %r = sdiv.i64 %a, %b
    ret %r
}

fn @w_udiv(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b):
    %r = udiv.i64 %a, %b
    ret %r
}

fn @w_srem(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b):
    %r = srem.i64 %a, %b
    ret %r
}

fn @w_urem(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b):
    %r = urem.i64 %a, %b
    ret %r
}

fn @w_bitwise(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b):
    %x = and.i64 %a, %b
    %y = or.i64 %a, %b
    %z = xor.i64 %x, %y
    ret %z
}

fn @w_shifts(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %s):
    %l = shl.i64 %a, %s
    %r1 = lshr.i64 %l, %s
    %r2 = ashr.i64 %a, %s
    %out = xor.i64 %r1, %r2
    ret %out
}

fn @w_icmp_suite(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b):
    %z = const.i64 0
    %b0 = const.i64 1
    %b1 = const.i64 2
    %b2 = const.i64 4
    %b3 = const.i64 8
    %b4 = const.i64 16
    %b5 = const.i64 32
    %c0 = icmp.eq %a, %b
    %c1 = icmp.ne %a, %b
    %c2 = icmp.slt %a, %b
    %c3 = icmp.sle %a, %b
    %c4 = icmp.ult %a, %b
    %c5 = icmp.ugt %a, %b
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

fn @w_loop_sum(i64) -> (i64) cc(c) {
entry(i64 %n):
    %z = const.i64 0
    jmp loop(%z, %z)
loop(i64 %i, i64 %acc):
    %c = icmp.slt %i, %n
    br %c, body(), done()
body():
    %acc2 = add.wrap.i64 %acc, %i
    %one = const.i64 1
    %i2 = add.wrap.i64 %i, %one
    jmp loop(%i2, %acc2)
done():
    ret %acc
}

fn @w_fib(i64) -> (i64) cc(c) {
entry(i64 %n):
    %two = const.i64 2
    %c = icmp.slt %n, %two
    br %c, base(), rec()
base():
    ret %n
rec():
    %c1 = const.i64 1
    %n1 = sub.wrap.i64 %n, %c1
    %n2 = sub.wrap.i64 %n, %two
    %f1 = call.i64 @w_fib(%n1)
    %f2 = call.i64 @w_fib(%n2)
    %s = add.wrap.i64 %f1, %f2
    ret %s
}

fn @w_gcd(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b):
    jmp loop(%a, %b)
loop(i64 %x, i64 %y):
    %z = const.i64 0
    %c = icmp.eq %y, %z
    br %c, done(), step()
step():
    %r = srem.i64 %x, %y
    jmp loop(%y, %r)
done():
    ret %x
}

fn @w_fp_math(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b):
    %fa = sitofp.f64 %a
    %fb = sitofp.f64 %b
    %s = fadd.f64 %fa, %fb
    %p = fmul.f64 %s, %fa
    %q = fdiv.f64 %p, %fb
    %out = fptosi.i64 %q
    ret %out
}

fn @w_stack_mem(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b):
    %s0 = stack_slot.noescape.ptr<as0> 16, align 8
    store %s0, %a
    %c8 = const.i64 8
    %s1 = ptr_add.ptr<as0> %s0, %c8
    store %s1, %b
    %v0 = load.i64 %s0
    %v1 = load.i64 %s1
    %sum = add.wrap.i64 %v0, %v1
    ret %sum
}

// --- Wasm 2.0/3.0 Extensions ---

// f32 scalar arithmetic, fext/ftrunc, fcmp, uitofp/fptoui, bitcast f32<->i32
fn @w_f32_full(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b):
    %fa = sitofp.f32 %a
    %fb = uitofp.f32 %b
    %sum = fadd.f32 %fa, %fb
    %dif = fsub.f32 %fa, %fb
    %neg = fneg.f32 %dif
    %prod = fmul.f32 %sum, %neg
    %d64 = fext.f64 %prod
    %r32 = ftrunc.f32 %d64
    %bits = bitcast.i32 %r32
    %rt = bitcast.f32 %bits
    %lt = fcmp.olt %fa, %fb
    %z = const.i64 0
    %bonus = const.i64 100
    %bval = select.i64 %lt, %bonus, %z
    %ival = fptosi.i64 %rt
    %out = add.wrap.i64 %ival, %bval
    ret %out
}

// IEEE-754 f64 intrinsics (fsqrt, fabs, ffloor, fceil, fmin, fmax, fma) + bitcast f64<->i64
fn @w_f64_intrins(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b):
    %fa = sitofp.f64 %a
    %fb = sitofp.f64 %b
    %abs_a = intrin.fabs.f64 %fa
    %sq = intrin.fsqrt.f64 %abs_a
    %fl = intrin.ffloor.f64 %sq
    %ce = intrin.fceil.f64 %sq
    %mn = intrin.fmin.f64 %fl, %fb
    %mx = intrin.fmax.f64 %ce, %fb
    %c2 = const.i64 2
    %f2 = sitofp.f64 %c2
    %acc = intrin.fma.f64 %mx, %f2, %mn
    %bits = bitcast.i64 %acc
    %rt = bitcast.f64 %bits
    %out = fptosi.i64 %rt
    ret %out
}

// Wasm 2.0 native sign-extension instructions: i32.extend8_s (0xc0), i32.extend16_s (0xc1),
// i64.extend8_s (0xc2), i64.extend16_s (0xc3), i64.extend32_s (0xc4)
fn @w_sext_native(i64) -> (i64) cc(c) {
entry(i64 %x):
    %b8 = trunc.i8 %x
    %b16 = trunc.i16 %x
    %b32 = trunc.i32 %x
    %s8_32 = sext.i32 %b8
    %s16_32 = sext.i32 %b16
    %s8_64 = sext.i64 %b8
    %s16_64 = sext.i64 %b16
    %s32_64 = sext.i64 %b32
    %p1 = sext.i64 %s8_32
    %p2 = sext.i64 %s16_32
    %t1 = add.wrap.i64 %s8_64, %s16_64
    %t2 = add.wrap.i64 %t1, %s32_64
    %t3 = add.wrap.i64 %t2, %p1
    %t4 = add.wrap.i64 %t3, %p2
    ret %t4
}

// Wasm bit-manipulation intrinsics: clz, ctz, popcnt, rotl, rotr
fn @w_bit_intrins(i64, i64) -> (i64) cc(c) {
entry(i64 %x, i64 %r):
    %lz = intrin.clz.i64 %x
    %tz = intrin.ctz.i64 %x
    %pc = intrin.popcnt.i64 %x
    %rl = intrin.rotl.i64 %x, %r
    %rr = intrin.rotr.i64 %rl, %r
    %c1 = add.wrap.i64 %lz, %tz
    %c2 = add.wrap.i64 %c1, %pc
    %c3 = add.wrap.i64 %c2, %rr
    ret %c3
}

// Wasm 3.0 native `return_call` (0x12) via mutual tail-recursion (N=5000 proves O(1) call stack!)
fn @w_tail_even(i64, i64) -> (i64) cc(c) {
entry(i64 %n, i64 %acc):
    %z = const.i64 0
    %c = icmp.sle %n, %z
    br %c, done(), step()
done():
    ret %acc
step():
    %one = const.i64 1
    %n1 = sub.wrap.i64 %n, %one
    %acc1 = add.wrap.i64 %acc, %one
    tailcall @w_tail_odd(%n1, %acc1)
}

fn @w_tail_odd(i64, i64) -> (i64) cc(c) {
entry(i64 %n, i64 %acc):
    %z = const.i64 0
    %c = icmp.sle %n, %z
    br %c, done(), step()
done():
    %c10 = const.i64 10
    %out = add.wrap.i64 %acc, %c10
    ret %out
step():
    %one = const.i64 1
    %n1 = sub.wrap.i64 %n, %one
    %acc1 = add.wrap.i64 %acc, %one
    tailcall @w_tail_even(%n1, %acc1)
}

// Wasm 2.0 SIMD128 (`0xFD` prefix + `0x7b` v128 locals): i32x4 splat/add/sub/mul/and/or/xor/min/max/
// cmp/bitselect/v128.store/v128.load/extract_lane/reduce_add_i32
fn @w_simd_i32x4(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b):
    %a32 = trunc.i32 %a
    %b32 = trunc.i32 %b
    %va = v128.splat.i32 %a32
    %vb = v128.splat.i32 %b32
    %vadd = v128.add.i32 %va, %vb
    %vsub = intrin.v128_sub_i32.v128 %vadd, %vb
    %vmul = v128.mul.i32 %vsub, %vb
    %vxor = intrin.v128_xor.v128 %vmul, %va
    %vxor2 = intrin.v128_xor.v128 %vxor, %va
    %vmin = intrin.v128_smin_i32.v128 %vxor2, %vadd
    %vmax = intrin.v128_smax_i32.v128 %vxor2, %vadd
    %vgt = intrin.v128_cmpgt_i32.v128 %vmax, %vmin
    %vsel = intrin.v128_bitselect.v128 %vgt, %vmax, %vmin
    %slot = stack_slot.noescape.ptr<as0> 16, align 16
    intrin.v128_store %slot, %vsel
    %vld = intrin.v128_load.v128 %slot
    %lane2 = v128.extract.i32 %vld, 2
    %red = intrin.v128_reduce_add_i32.i32 %vld
    %l64 = sext.i64 %lane2
    %r64 = sext.i64 %red
    %out = add.wrap.i64 %l64, %r64
    ret %out
}

// Wasm 2.0 SIMD128 f64x2 + i64x2: splat_f64, add_f64, sub_f64, mul_f64, load/store, reduce_add_f64, add_i64
fn @w_simd_f64x2(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b):
    %fa = sitofp.f64 %a
    %fb = sitofp.f64 %b
    %va = intrin.v128_splat_f64.v128 %fa
    %vb = intrin.v128_splat_f64.v128 %fb
    %vsum = intrin.v128_add_f64.v128 %va, %vb
    %vdif = intrin.v128_sub_f64.v128 %vsum, %vb
    %vprd = intrin.v128_mul_f64.v128 %vdif, %vb
    %slot = stack_slot.noescape.ptr<as0> 16, align 16
    intrin.v128_store %slot, %vprd
    %vld = intrin.v128_load.v128 %slot
    %red = intrin.v128_reduce_add_f64.f64 %vld
    %out = fptosi.i64 %red
    ret %out
}

// Wasm 2.0 SIMD128 f32x4: load 4x f32 from stack -> v128.add.f32 -> v128_mul_f32 -> store -> read back
fn @w_simd_f32x4(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b):
    %fa = sitofp.f32 %a
    %fb = sitofp.f32 %b
    %ia = bitcast.i32 %fa
    %ib = bitcast.i32 %fb
    %va = v128.splat.i32 %ia
    %vb = v128.splat.i32 %ib
    %vadd = v128.add.f32 %va, %vb
    %vmul = intrin.v128_mul_f32.v128 %vadd, %vb
    %e0 = v128.extract.i32 %vmul, 0
    %f0 = bitcast.f32 %e0
    %out = fptosi.i64 %f0
    ret %out
}

// Wasm 2.0 SIMD128 i64x2 add via memory roundtrip
fn @w_simd_i64x2(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b):
    %s1 = stack_slot.noescape.ptr<as0> 16, align 16
    %s2 = stack_slot.noescape.ptr<as0> 16, align 16
    %c8 = const.i64 8
    store %s1, %a
    %s1_hi = ptr_add.ptr<as0> %s1, %c8
    store %s1_hi, %b
    store %s2, %b
    %s2_hi = ptr_add.ptr<as0> %s2, %c8
    store %s2_hi, %a
    %v1 = intrin.v128_load.v128 %s1
    %v2 = intrin.v128_load.v128 %s2
    %vs = intrin.v128_add_i64.v128 %v1, %v2
    intrin.v128_store %s1, %vs
    %lo = load.i64 %s1
    %hi = load.i64 %s1_hi
    %out = add.wrap.i64 %lo, %hi
    ret %out
}

// Wasm 2.0 Bulk Memory (`memory.fill` + `memory.copy`) + SIMD128 `v128_and`/`v128_or`/`cmpeq`/`reduce_smin`/`smax`
fn @w_bulk_and_simd_extra(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b):
    %buf1 = stack_slot.noescape.ptr<as0> 16, align 16
    %buf2 = stack_slot.noescape.ptr<as0> 16, align 16
    %c16 = const.i64 16
    %fill = const.i32 7
    intrin.memset %buf1, %fill, %c16
    intrin.memcpy %buf2, %buf1, %c16
    %b0 = load.i8 %buf2
    %b0_64 = zext.i64 %b0
    %a32 = trunc.i32 %a
    %b32 = trunc.i32 %b
    %va = v128.splat.i32 %a32
    %vb = v128.splat.i32 %b32
    %vand = intrin.v128_and.v128 %va, %vb
    %vor = intrin.v128_or.v128 %va, %vb
    %veq = intrin.v128_cmpeq_i32.v128 %va, %vb
    %vsel = intrin.v128_bitselect.v128 %veq, %vand, %vor
    %rmin = intrin.v128_reduce_smin_i32.i32 %vsel
    %rmax = intrin.v128_reduce_smax_i32.i32 %vsel
    %m1 = sext.i64 %rmin
    %m2 = sext.i64 %rmax
    %s1 = add.wrap.i64 %m1, %m2
    %out = add.wrap.i64 %s1, %b0_64
    ret %out
}

// Atomic RMW ops (`atomic_xchg`, `atomic_and`, `atomic_or`, `atomic_add`) over stack slot
fn @w_atomic_rmw(i64, i64) -> (i64) cc(c) {
entry(i64 %init, i64 %mask):
    %s = stack_slot.ptr<as0> 8, align 8
    store %s, %init, align 8
    %c5 = const.i64 5
    %old0 = atomic_add.seq_cst.i64 %s, %c5
    %old1 = atomic_or.acq_rel.i64 %s, %mask
    %c255 = const.i64 255
    %old2 = atomic_and.acq_rel.i64 %s, %c255
    %c999 = const.i64 999
    %old3 = atomic_xchg.seq_cst.i64 %s, %c999
    %fin = atomic_load.seq_cst.i64 %s
    %t1 = add.wrap.i64 %old0, %old1
    %t2 = add.wrap.i64 %t1, %old2
    %t3 = add.wrap.i64 %t2, %old3
    %out = add.wrap.i64 %t3, %fin
    ret %out
}

// Wave 5: Narrow-width atomics (`i8`/`i16`) with neighbor-byte isolation & wrap-around
fn @w_atomic_narrow(i64, i64) -> (i64) cc(c) {
entry(i64 %init8, i64 %delta8):
    %buf = stack_slot.ptr<as0> 8, align 8
    %c1 = const.i64 1
    %c2 = const.i64 2
    %c4 = const.i64 4
    %g0 = const.i8 170
    %g2 = const.i8 187
    %p1 = ptr_add.ptr<as0> %buf, %c1
    %p2 = ptr_add.ptr<as0> %buf, %c2
    %v0 = trunc.i8 %init8
    %d0 = trunc.i8 %delta8
    store %buf, %g0, align 1
    atomic_store.seq_cst.i8 %p1, %v0
    store %p2, %g2, align 1
    %old_add = atomic_add.seq_cst.i8 %p1, %d0
    %cur8 = atomic_load.seq_cst.i8 %p1
    %chk0 = load.i8 %buf, align 1
    %chk2 = load.i8 %p2, align 1
    %p4 = ptr_add.ptr<as0> %buf, %c4
    %h_init = const.i16 65530
    atomic_store.seq_cst.i16 %p4, %h_init
    %h_d = const.i16 10
    %h_old = atomic_add.seq_cst.i16 %p4, %h_d
    %h_cur = atomic_load.seq_cst.i16 %p4
    %z0 = zext.i64 %old_add
    %z1 = zext.i64 %cur8
    %z2 = zext.i64 %chk0
    %z3 = zext.i64 %chk2
    %z4 = zext.i64 %h_old
    %z5 = zext.i64 %h_cur
    %s1 = add.wrap.i64 %z0, %z1
    %s2 = add.wrap.i64 %s1, %z2
    %s3 = add.wrap.i64 %s2, %z3
    %s4 = add.wrap.i64 %s3, %z4
    %res = add.wrap.i64 %s4, %z5
    ret %res
}
"""

GPU_KERNEL_KIR = """module "gpu_compute"

fn @workgroup_math_kernel() -> () cc(c) {
entry():
    %sh = stack_slot.ptr<shared> 64, align 4
    %a = const.i32 7
    %b = const.i32 13
    %sum = add.wrap.i32 %a, %b
    %prod = mul.wrap.i32 %sum, %b
    %diff = sub.wrap.i32 %prod, %a
    barrier
    ret
}
"""

# P0-7 Fail-closed negative control: raw `ptr<as0>` global buffer params + `load`/`store`
# MUST be rejected with non-zero exit (never silently dropped into a hollow kernel!).
GPU_UNSUPPORTED_PTR_KERNEL_KIR = """module "gpu_vec_add"

fn @vec_add_kernel(ptr<as0>, ptr<as0>, ptr<as0>, i64) -> (i64) cc(c) {
entry(ptr<as0> %a, ptr<as0> %b, ptr<as0> %out, i64 %idx):
    %c3 = const.i64 3
    %off = shl.i64 %idx, %c3
    %pa = ptr_add.ptr<as0> %a, %off
    %pb = ptr_add.ptr<as0> %b, %off
    %po = ptr_add.ptr<as0> %out, %off
    %va = load.i64 %pa
    %vb = load.i64 %pb
    %sum = add.wrap.i64 %va, %vb
    store %po, %sum
    ret %sum
}
"""


def sext_n(x: int, bits: int) -> int:
    m = (1 << bits) - 1
    v = x & m
    if v >= (1 << (bits - 1)):
        v -= 1 << bits
    return v


def exp_sext_native(x: int) -> int:
    return 2 * sext_n(x, 8) + 2 * sext_n(x, 16) + sext_n(x, 32)


WASM_TESTS: list[tuple[str, list[int], int]] = [
    ("w_add_wrap", [123456789, 987654321], 1111111110),
    ("w_add_wrap", [(1 << 63) - 1, 1], -(1 << 63)),
    ("w_add_wrap", [-(1 << 63), -1], (1 << 63) - 1),
    ("w_sub_wrap", [-(1 << 63), 1], (1 << 63) - 1),
    ("w_sub_wrap", [42, 100], -58),
    ("w_mul_wrap", [-12345, 67890], -838102050),
    ("w_mul_wrap", [0x100000000, 0x100000000], 0),
    ("w_sdiv", [-100, 7], -14),
    ("w_sdiv", [100, -7], -14),
    ("w_sdiv", [-100, -7], 14),
    ("w_udiv", [100, 7], 14),
    ("w_udiv", [-1, 2], (1 << 63) - 1),
    ("w_srem", [-100, 7], -2),
    ("w_srem", [100, -7], 2),
    ("w_urem", [100, 7], 2),
    ("w_urem", [-1, 10], 5),
    ("w_bitwise", [0x0F0F0F0F, 0x00FF00FF], 0x0FF00FF0),
    ("w_bitwise", [-1, 0], -1),
    ("w_shifts", [-16, 2], (((-16 << 2) & ((1 << 64) - 1)) >> 2) ^ (-4)),
    ("w_shifts", [0x12345678, 4], 0x12345678 ^ 0x01234567),
    ("w_icmp_suite", [5, 5], 1 | 8),
    ("w_icmp_suite", [-1, 1], 2 | 4 | 8 | 32),
    ("w_icmp_suite", [1, -1], 2 | 16),
    ("w_icmp_suite", [10, 20], 2 | 4 | 8 | 16),
    ("w_loop_sum", [0], 0),
    ("w_loop_sum", [100], 4950),
    ("w_loop_sum", [1000], 499500),
    ("w_fib", [0], 0),
    ("w_fib", [1], 1),
    ("w_fib", [15], 610),
    ("w_gcd", [1071, 462], 21),
    ("w_gcd", [270, 192], 6),
    ("w_fp_math", [10, 5], 30),
    ("w_fp_math", [100, 4], 2600),
    ("w_stack_mem", [1234, 5678], 6912),
    ("w_stack_mem", [-999, 1000], 1),
    # Wasm 2.0/3.0 f32 + f64 intrinsics + bitcast
    ("w_f32_full", [3, 5], 116),       # (3+5)*(-(3-5)) = 16 + bonus 100 (3 < 5)
    ("w_f32_full", [10, 4], -84),      # (10+4)*(-(10-4)) = -84 + bonus 0
    ("w_f64_intrins", [-25, 4], 14),   # sqrt(25)=5, min(5,4)=4, max(5,4)=5, fma(5,2,4)=14
    ("w_f64_intrins", [-10, 2], 10),   # sqrt(10)=3.162 -> fl=3, ce=4 -> min(3,2)=2, max(4,2)=4 -> 4*2+2=10
    # Wasm 2.0 native sign-extension ops (`0xc0..0xc4`)
    ("w_sext_native", [0x80], exp_sext_native(0x80)),
    ("w_sext_native", [0xFF80], exp_sext_native(0xFF80)),
    ("w_sext_native", [0x800000FF], exp_sext_native(0x800000FF)),
    ("w_sext_native", [127], exp_sext_native(127)),
    # Bit-manipulation intrinsics (`clz`, `ctz`, `popcnt`, `rotl`, `rotr`)
    ("w_bit_intrins", [0x80, 7], 56 + 7 + 1 + 0x80),
    ("w_bit_intrins", [1, 13], 63 + 0 + 1 + 1),
    # Wasm 3.0 `return_call` (0x12) mutual tail-recursion (depth 5000 = O(1) stack!)
    ("w_tail_even", [0, 7], 7),
    ("w_tail_even", [1, 7], 18),
    ("w_tail_even", [5000, 0], 5000),
    ("w_tail_even", [5001, 0], 5011),
    # Wasm 2.0 SIMD128 (`0xFD` prefix + `0x7b` v128 locals)
    ("w_simd_i32x4", [7, 5], 35 * 5),          # max(35, 12)=35 -> lane2=35 + reduce=140 -> 175
    ("w_simd_i32x4", [-3, 2], (-1) * 5),       # a*b=-6, a+b=-1 -> max=-1 -> -1 + -4 = -5
    ("w_simd_f64x2", [6, 7], 84),              # 2 lanes of (6*7)=42 -> reduce=84
    ("w_simd_f64x2", [-9, 4], -72),            # 2 lanes of (-36) -> reduce=-72
    ("w_simd_f32x4", [3, 4], 28),              # (3+4)*4 = 28
    ("w_simd_i64x2", [100, 250], 700),         # [100+250, 250+100] -> 350+350 = 700
    ("w_simd_i64x2", [-50, 125], 150),         # [75, 75] -> 150
    # Wasm 2.0 Bulk Memory (`memory.fill`/`memory.copy`) + extra SIMD128 (`and`/`or`/`cmpeq`/`reduce_smin`/`smax`)
    ("w_bulk_and_simd_extra", [0x0F, 0x33], 2 * (0x0F | 0x33) + 7),
    ("w_bulk_and_simd_extra", [42, 42], 2 * 42 + 7),
    # Atomic RMW (`atomic_add`, `atomic_or`, `atomic_and`, `atomic_xchg`)
    ("w_atomic_rmw", [10, 0x100], 10 + 15 + (15 | 0x100) + ((15 | 0x100) & 255) + 999),
    ("w_atomic_rmw", [0x50, 0x0A], 0x50 + 0x55 + (0x55 | 0x0A) + ((0x55 | 0x0A) & 255) + 999),
    # Narrow-width atomics (`i8`/`i16`) with neighbor-byte isolation & wrap-around
    ("w_atomic_narrow", [253, 5], 253 + 2 + 170 + 187 + 65530 + 4),
    ("w_atomic_narrow", [100, 20], 100 + 120 + 170 + 187 + 65530 + 4),
]


def norm_s64(v: int) -> int:
    return ((v + (1 << 63)) % (1 << 64)) - (1 << 63)


def find_wasmvm(cli_path: str | None) -> str | None:
    if cli_path:
        return cli_path if os.path.isfile(cli_path) else None
    candidates = [
        "/Users/lijie/source/taut-lang/wasmvm/bin/wasmvm",
        os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "wasmvm", "bin", "wasmvm")),
        shutil.which("wasmvm") or "",
    ]
    for c in candidates:
        if c and os.path.isfile(c) and os.access(c, os.X_OK):
            return c
    return None


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--kova", default=os.path.expanduser("~/.local/bin/kova"))
    ap.add_argument("--wasmvm", default=None, help="Path to pure-Taut wasmvm binary (auto-detected if omitted)")
    args = ap.parse_args()

    wasmtime = shutil.which("wasmtime")
    if not wasmtime:
        print("ERR: wasmtime not found on PATH", file=sys.stderr)
        return 1
    wasmvm = find_wasmvm(args.wasmvm)

    with tempfile.TemporaryDirectory(prefix="kova_wasm_gpu_") as tmp:
        # 1. Wasm 2.0/3.0 compilation & opcode presence audit
        wkir = os.path.join(tmp, "wasm_spec.kir")
        wasm_out = os.path.join(tmp, "wasm_spec.wasm")
        with open(wkir, "w", encoding="utf-8") as f:
            f.write(WASM_SPEC_KIR)
        run_cmd([args.kova, "compile", wkir, "wasm32", wasm_out, "-O2"])

        wasm_bytes = open(wasm_out, "rb").read()
        if wasm_bytes[:8] != b"\x00asm\x01\x00\x00\x00":
            raise RuntimeError(f"Invalid Wasm header: {wasm_bytes[:8]!r}")
        for tag_name, needle in [
            ("v128 local valtype (0x7b)", b"\x7b"),
            ("SIMD128 prefix (0xfd)", b"\xfd"),
            ("Wasm 3.0 return_call (0x12)", b"\x12"),
            ("Wasm 2.0 i64.extend8_s (0xc2)", b"\xc2"),
            ("Wasm 2.0 i64.extend16_s (0xc3)", b"\xc3"),
        ]:
            if needle not in wasm_bytes:
                raise RuntimeError(f"Expected {tag_name} in emitted Wasm binary ({len(wasm_bytes)}B)")

        # 1a. Live execution in `wasmtime`
        passed = 0
        for fname, fargs, expected in WASM_TESTS:
            cmd = [wasmtime, "--invoke", fname, wasm_out] + [str(a) for a in fargs]
            out = run_cmd(cmd).strip().splitlines()[-1].strip()
            got = int(out)
            if norm_s64(got) != norm_s64(expected):
                raise RuntimeError(f"Wasmtime mismatch on {fname}({fargs}): got {norm_s64(got)}, exp {norm_s64(expected)}")
            passed += 1
        print(
            f"WASM 2.0/3.0 SPEC (wasmtime) PASS: {passed}/{passed} cases verified "
            f"({len(wasm_bytes)}B .wasm; f32/f64+sext+return_call+SIMD128 bit-exact)!"
        )

        # 1b. Live validation + execution in pure-Taut `wasmvm` (Kova -> WasmVM closed loop!)
        if wasmvm:
            val_out = run_cmd([wasmvm, "validate", "--profile", "core3", wasm_out]).strip()
            val_json = json.loads(val_out)
            if not val_json.get("ok"):
                raise RuntimeError(f"wasmvm validate failed: {val_out}")
            vm_passed = 0
            for fname, fargs, expected in WASM_TESTS:
                cmd = [
                    wasmvm,
                    "run",
                    "--backend",
                    "interpreter",
                    "--profile",
                    "core3",
                    "--export",
                    fname,
                    wasm_out,
                    "--",
                ] + [str(a) for a in fargs]
                out = run_cmd(cmd).strip()
                res_json = json.loads(out)
                got = int(res_json["results"][0]["value"])
                if norm_s64(got) != norm_s64(expected):
                    raise RuntimeError(f"WasmVM mismatch on {fname}({fargs}): got {norm_s64(got)}, exp {norm_s64(expected)}")
                vm_passed += 1
            print(
                f"WASM 2.0/3.0 PURE-TAUT CLOSED LOOP (Kova -> wasmvm core3) PASS: "
                f"{vm_passed}/{vm_passed} cases validated & executed bit-exact!"
            )
        else:
            print("WASMVM NOTE: wasmvm binary not found (skipped pure-Taut WasmVM loop)")

        # 2. GPU SPIR-V binary structural + spirv-val validation
        gkir = os.path.join(tmp, "gpu.kir")
        spv_out = os.path.join(tmp, "gpu.spv")
        msl_out = os.path.join(tmp, "gpu.metal")
        wgsl_out = os.path.join(tmp, "gpu.wgsl")
        cuda_out = os.path.join(tmp, "gpu.cu")
        with open(gkir, "w", encoding="utf-8") as f:
            f.write(GPU_KERNEL_KIR)

        run_cmd([args.kova, "emit-gpu", gkir, "spv", spv_out])
        spv_bytes = open(spv_out, "rb").read()
        if len(spv_bytes) < 20 or (len(spv_bytes) % 4) != 0:
            raise RuntimeError(f"Invalid SPIR-V byte length: {len(spv_bytes)}")
        magic, ver, gen, bound, schema = struct.unpack_from("<5I", spv_bytes, 0)
        if magic != 0x07230203 or schema != 0 or bound < 2:
            raise RuntimeError(f"Invalid SPIR-V header: magic={hex(magic)} ver={hex(ver)} bound={bound}")
        # Decode SPIR-V instruction stream and verify real compute ops (not a hollow shell!).
        spv_opcodes: set[int] = set()
        w_off = 20
        while w_off < len(spv_bytes):
            (hdr_w,) = struct.unpack_from("<I", spv_bytes, w_off)
            wc = hdr_w >> 16
            op = hdr_w & 0xFFFF
            if wc < 1 or w_off + wc * 4 > len(spv_bytes):
                raise RuntimeError(f"Corrupt SPIR-V instruction word at byte {w_off}: wc={wc} op={op}")
            spv_opcodes.add(op)
            w_off += wc * 4
        for req_name, req_op in [
            ("OpVariable(59)", 59),
            ("OpIAdd(128)", 128),
            ("OpISub(130)", 130),
            ("OpIMul(132)", 132),
            ("OpControlBarrier(224)", 224),
        ]:
            if req_op not in spv_opcodes:
                raise RuntimeError(f"SPIR-V output missing expected compute op {req_name}: got {sorted(spv_opcodes)}")
        spv_val_note = "header+compute-ops verified"
        spirv_val = shutil.which("spirv-val")
        if spirv_val:
            run_cmd([spirv_val, spv_out])
            spv_val_note = "spirv-val 100% PASS"
        print(f"GPU SPIR-V PASS: {len(spv_bytes)}B binary (magic=0x07230203, ver=0x{ver:08x}, bound={bound}, {spv_val_note})")

        # 3. GPU WGSL + CUDA + Metal MSL (live Apple `xcrun metal` compile on macOS!)
        run_cmd([args.kova, "emit-gpu", gkir, "wgsl", wgsl_out])
        run_cmd([args.kova, "emit-gpu", gkir, "cuda", cuda_out])
        run_cmd([args.kova, "emit-gpu", gkir, "msl", msl_out])
        wgsl_text = open(wgsl_out, "r", encoding="utf-8").read()
        for tok in ["var<workgroup>", " + ", " * ", " - ", "workgroupBarrier()"]:
            if tok not in wgsl_text:
                raise RuntimeError(f"WGSL output missing `{tok}`:\n{wgsl_text}")
        cuda_text = open(cuda_out, "r", encoding="utf-8").read()
        for tok in [".shared", "add.s32", "mul.lo.s32", "sub.s32", "bar.sync 0;"]:
            if tok not in cuda_text:
                raise RuntimeError(f"CUDA PTX output missing `{tok}`:\n{cuda_text}")
        msl_text = open(msl_out, "r", encoding="utf-8").read()
        for tok in ["kernel void", "threadgroup uint", " + ", " * ", " - ", "threadgroup_barrier"]:
            if tok not in msl_text:
                raise RuntimeError(f"Unexpected Metal MSL output (missing `{tok}`):\n{msl_text[:400]}")
        metal_note = "MSL text verified"
        if platform.system().lower() == "darwin":
            find_m = subprocess.run(["xcrun", "-sdk", "macosx", "--find", "metal"], capture_output=True, text=True)
            if find_m.returncode == 0 and find_m.stdout.strip():
                air_out = os.path.join(tmp, "gpu.air")
                p = subprocess.run(["xcrun", "-sdk", "macosx", "metal", "-c", msl_out, "-o", air_out], capture_output=True, text=True)
                if p.returncode == 0 and os.path.exists(air_out):
                    metal_note = f"xcrun metal -> {os.path.getsize(air_out)}B AIR PASS"
                else:
                    raise RuntimeError(f"Apple Metal shader compiler rejected emitted MSL:\n{p.stderr}\n--- MSL ---\n{msl_text}")
        print(f"GPU SHADERS PASS: WGSL ({os.path.getsize(wgsl_out)}B), CUDA ({os.path.getsize(cuda_out)}B), Metal MSL ({os.path.getsize(msl_out)}B, {metal_note})!")

        # 4. P0-7 Negative Control: unsupported `ptr<as0>` params + `load`/`store` MUST fail closed!
        bad_gkir = os.path.join(tmp, "gpu_unsupported_ptr.kir")
        with open(bad_gkir, "w", encoding="utf-8") as f:
            f.write(GPU_UNSUPPORTED_PTR_KERNEL_KIR)
        for be, ext in [("spv", "spv"), ("wgsl", "wgsl"), ("cuda", "ptx"), ("msl", "metal")]:
            bad_out = os.path.join(tmp, f"bad_ptr_{be}.{ext}")
            p = subprocess.run([args.kova, "emit-gpu", bad_gkir, be, bad_out], capture_output=True, text=True)
            msg = (p.stdout + "\n" + p.stderr).strip()
            if p.returncode == 0 or os.path.exists(bad_out):
                raise RuntimeError(
                    f"P0-7 FAIL: emit-gpu {be} silently accepted unsupported ptr<as0> kernel! "
                    f"rc={p.returncode}, exists={os.path.exists(bad_out)}, msg={msg}"
                )
            if "ptr<as0>" not in msg:
                raise RuntimeError(f"P0-7 FAIL: emit-gpu {be} unexpected error message: {msg}")
        print("GPU P0-7 FAIL-CLOSED NEG-CTRL PASS: spv/wgsl/cuda/msl all rejected raw ptr<as0> kernel with 0 output files!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
