#!/usr/bin/env python3
"""scripts/verify_smt_z3.py — 64-Bit Z3 SMT-LIB2 Proof Replayer (Track B+ & Multi-Block Alive2 TV)

Verifies two layers live with Z3:
  1. Track B+ (13 standalone .smt2 suites covering 50+ 64-bit rules + 3 negative controls)
  2. Live Alive2-Style Multi-Block + Symbolic Memory Translation Validation (`kova opt` -> `kova verify-equiv`):
     - Multi-block diamond `br` -> `select` if-conversion (`unsat`)
     - Multi-block `stack_slot`/`store`/`load` -> `mem2reg` SSA promotion (`unsat`)
     - Caller-visible pointer `load`/`store` forwarding (`QF_ABV` heap array, `unsat`)
     - Multi-block dominating guard + `vrp` branch pruning / `.ovf` elision (`unsat`)
     - Negative Control: corrupted caller pointer store MUST be refuted (`sat`)!
"""

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time


LIVE_TV_CASES = [
    (
        "tv_01_diamond_ifcvt",
        "diamond",
        "-O2",
        """module "tv_diamond"
fn @diamond(i64, i64, i64) -> (i64) cc(c) {
entry(i64 %c, i64 %a, i64 %b):
    %z = const.i64 0
    %cond = icmp.sgt %c, %z
    br %cond, then_b(), else_b()
then_b():
    %c1 = const.i64 1
    %r1 = add.wrap.i64 %a, %c1
    jmp merge(%r1)
else_b():
    %c2 = const.i64 2
    %r2 = add.wrap.i64 %b, %c2
    jmp merge(%r2)
merge(i64 %res):
    ret %res
}
""",
    ),
    (
        "tv_02_mem2reg_stack_slot",
        "slot_acc",
        "-O2",
        """module "tv_mem2reg"
fn @slot_acc(i64, i64) -> (i64) cc(c) {
entry(i64 %x, i64 %y):
    %s = stack_slot.noescape.ptr<as0> 8, align 8
    store %s, %x
    %v = load.i64 %s
    %r = add.wrap.i64 %v, %y
    store %s, %r
    %out = load.i64 %s
    ret %out
}
""",
    ),
    (
        "tv_03_heap_load_forwarding",
        "heap_fwd",
        "-O2",
        """module "tv_heap"
fn @heap_fwd(ptr<as0>, i64) -> (i64) cc(c) {
entry(ptr<as0> %p, i64 %v):
    store %p, %v
    %a = load.i64 %p
    %b = add.wrap.i64 %a, %v
    ret %b
}
""",
    ),
    (
        "tv_04_vrp_ovf_elision",
        "guarded_inc",
        "-O2",
        """module "tv_vrp"
fn @guarded_inc(i64) -> (i64) cc(c) {
entry(i64 %x):
    %lo = const.i64 0
    %hi = const.i64 100
    %c1 = icmp.sge %x, %lo
    br %c1, chk_hi(), ret_zero()
chk_hi():
    %c2 = icmp.sle %x, %hi
    br %c2, body(), ret_zero()
body():
    %one = const.i64 1
    %y = add.ovf.i64 %x, %one
    ret %y
ret_zero():
    %z = const.i64 0
    ret %z
}
""",
    ),
    (
        "tv_05_bitcast_ptr_alias",
        "bc_alias",
        "-O2",
        """module "tv_bc_alias"
fn @bc_alias() -> (i64) cc(c) {
entry():
    %s = stack_slot.ptr<as0> 8, align 8
    %z = const.i64 0
    store %s, %z, align 8
    %iv = bitcast.i64 %s
    %p = bitcast.ptr<as0> %iv
    %v = const.i64 12345
    store %p, %v, align 8
    %r = load.i64 %s, align 8
    ret %r
}
""",
    ),
    (
        "tv_06_switch_chain_merge",
        "sw_merge",
        "-O2",
        """module "tv_sw_merge"
fn @sw_merge(i64) -> (i64) cc(c) {
entry(i64 %k):
    switch %k, def1(), [0 => c0(), 1 => c1()]
def1():
    switch %k, def2(), [2 => c2(), 3 => c3()]
c0():
    %r0 = const.i64 10
    ret %r0
c1():
    %r1 = const.i64 20
    ret %r1
c2():
    %r2 = const.i64 30
    ret %r2
c3():
    %r3 = const.i64 40
    ret %r3
def2():
    %rd = const.i64 99
    ret %rd
}
""",
    ),
    (
        "tv_07_narrow_store_load_fwd",
        "narrow_mem",
        "-O2",
        """module "tv_narrow_mem"
fn @narrow_mem(ptr<as0>, i64) -> (i64) cc(c) {
entry(ptr<as0> %p, i64 %v):
    %b0 = trunc.i8 %v
    %c8 = const.i64 8
    %hi = lshr.i64 %v, %c8
    %b1 = trunc.i8 %hi
    %c1 = const.i64 1
    %p1 = ptr_add.ptr<as0> %p, %c1
    store %p, %b0, align 1
    store %p1, %b1, align 1
    %r0 = load.i8 %p, align 1
    %r1 = load.i8 %p1, align 1
    %z0 = zext.i64 %r0
    %z1 = zext.i64 %r1
    %s1 = shl.i64 %z1, %c8
    %res = or.i64 %z0, %s1
    ret %res
}
""",
    ),
    (
        "tv_10_atomic_rmw_xchg_and_or",
        "rmw_seq",
        "-O2",
        """module "tv_atomic_rmw"
fn @rmw_seq(ptr<as0>, i64, i64, i64) -> (i64) cc(c) {
entry(ptr<as0> %p, i64 %v0, i64 %mask, i64 %bits):
    %old0 = atomic_xchg.seq_cst.i64 %p, %v0
    %old1 = atomic_and.acq_rel.i64 %p, %mask
    %old2 = atomic_or.seq_cst.i64 %p, %bits
    %s0 = add.wrap.i64 %old0, %old1
    %res = xor.i64 %s0, %old2
    ret %res
}
""",
    ),
    (
        "tv_11_narrow_atomic_i8_i16_cas",
        "narrow_rmw",
        "-O2",
        """module "tv_narrow_atomic"
fn @narrow_rmw(ptr<as0>, i8, i8, i16) -> (i64) cc(c) {
entry(ptr<as0> %p, i8 %d8, i8 %m8, i16 %h16):
    %o0 = atomic_add.seq_cst.i8 %p, %d8
    %o1 = atomic_or.acq_rel.i8 %p, %m8
    %o2 = atomic_and.acq_rel.i8 %p, %m8
    %o3 = atomic_cas.seq_cst.i8 %p, %o2, %d8
    %c2 = const.i64 2
    %p2 = ptr_add.ptr<as0> %p, %c2
    %h0 = atomic_xchg.seq_cst.i16 %p2, %h16
    %z0 = zext.i64 %o0
    %z1 = zext.i64 %o1
    %z2 = zext.i64 %o3
    %z3 = zext.i64 %h0
    %s1 = add.wrap.i64 %z0, %z1
    %s2 = add.wrap.i64 %s1, %z2
    %res = xor.i64 %s2, %z3
    ret %res
}
""",
    ),
    (
        "tv_12_volatile_load_store_preserve",
        "vol_seq",
        "-O2",
        """module "tv_volatile"
fn @vol_seq(ptr<as0>, i64, i64) -> (i64) cc(c) {
entry(ptr<as0> %p, i64 %a, i64 %b):
    store.volatile %p, %a, align 8
    store.volatile %p, %b, align 8
    %x0 = load.volatile.i64 %p, align 8
    %x1 = load.volatile.i64 %p, align 8
    %s = add.wrap.i64 %x0, %x1
    ret %s
}
""",
    ),
    (
        "tv_14_bool_zext_double_icmp",
        "bool_dbl",
        "-O2",
        """module "tv_bool_dbl"
fn @bool_dbl(i32, i32, i64, i64) -> (i64) cc(c) {
entry(i32 %a, i32 %b, i64 %x, i64 %y):
    %lt = icmp.slt %a, %b
    %z = zext.i32 %lt
    %c0 = const.i32 0
    %c1 = const.i32 1
    %k1 = icmp.eq %z, %c0
    %k2 = icmp.ne %c0, %z
    %k3 = icmp.eq %z, %c1
    %v1 = select.i64 %k1, %x, %y
    %v2 = select.i64 %k2, %v1, %x
    %v3 = select.i64 %k3, %v2, %y
    ret %v3
}
""",
    ),
    (
        "tv_15_asym_diamond_ifcvt",
        "asym_ifcvt",
        "-O2",
        """module "tv_asym_ifcvt"
fn @asym_ifcvt(i32, i64, i64) -> (i64) cc(c) {
entry(i32 %k, i64 %a, i64 %b):
    %c0 = const.i32 0
    %cond = icmp.ne %k, %c0
    br %cond, then_b(), else_b()
then_b():
    %c7 = const.i64 7
    %t1 = add.wrap.i64 %a, %c7
    %t2 = xor.i64 %t1, %b
    jmp merge(%t2)
else_b():
    jmp merge(%b)
merge(i64 %res):
    ret %res
}
""",
    ),
    (
        "tv_16_mul_pow2_plus1_strength_red",
        "mul_p2p1",
        "-O2",
        """module "tv_mul_p2p1"
fn @mul_p2p1(i32, i64) -> (i64) cc(c) {
entry(i32 %a, i64 %b):
    %c3 = const.i32 3
    %c17 = const.i32 17
    %c33 = const.i64 33
    %m1 = mul.wrap.i32 %a, %c3
    %m2 = mul.wrap.i32 %m1, %c17
    %z = zext.i64 %m2
    %m3 = mul.wrap.i64 %b, %c33
    %r = add.wrap.i64 %z, %m3
    ret %r
}
""",
    ),
    (
        "tv_17_sext_narrow_load_and_store_trunc",
        "sext_narrow_rw",
        "-O2",
        """module "tv_sext_narrow_rw"
fn @sext_narrow_rw(ptr<as0>, i64) -> (i64) cc(c) {
entry(ptr<as0> %p, i64 %v):
    %t16 = trunc.i16 %v
    store %p, %t16, align 2
    %ld = load.i16 %p, align 2
    %sx = sext.i64 %ld
    ret %sx
}
""",
    ),
    (
        "tv_18_divconst_u64_big_s64_negpow2_min",
        "divc_fast",
        "-O2",
        """module "tv_divc_fast"
fn @divc_fast(i64) -> (i64) cc(c) {
entry(i64 %n):
    %cbig = const.i64 -9223372036854775807
    %cm8 = const.i64 -8
    %cmin = const.i64 -9223372036854775808
    %qbig = udiv.i64 %n, %cbig
    %rbig = urem.i64 %n, %cbig
    %qm8 = sdiv.i64 %n, %cm8
    %qmin = sdiv.i64 %n, %cmin
    %s1 = add.wrap.i64 %qbig, %rbig
    %s2 = add.wrap.i64 %s1, %qm8
    %s3 = add.wrap.i64 %s2, %qmin
    ret %s3
}
""",
    ),
    (
        "tv_19_divconst_u64_pow2_63_and_srem_neg_pow2",
        "divc_rem",
        "-O2",
        """module "tv_divc_rem"
fn @divc_rem(i64) -> (i64) cc(c) {
entry(i64 %n):
    %cp63 = const.i64 -9223372036854775808
    %cm16 = const.i64 -16
    %qp63 = udiv.i64 %n, %cp63
    %rp63 = urem.i64 %n, %cp63
    %rm16 = srem.i64 %n, %cm16
    %rmin = srem.i64 %n, %cp63
    %s1 = add.wrap.i64 %qp63, %rp63
    %s2 = add.wrap.i64 %s1, %rm16
    %s3 = add.wrap.i64 %s2, %rmin
    ret %s3
}
""",
    ),
    (
        "tv_20_wave13_trunc_ashr_shl_peel",
        "trunc_peel",
        "-O3",
        """module "tv_trunc_peel"
fn @trunc_peel(i32, i32) -> (i32) cc(c) {
entry(i32 %a, i32 %b):
    %sa = sext.i64 %a
    %sb = sext.i64 %b
    %sum = add.wrap.i64 %sa, %sb
    %c32 = const.i64 32
    %sh = shl.i64 %sum, %c32
    %as = ashr.i64 %sh, %c32
    %r = trunc.i32 %as
    ret %r
}
""",
    ),
    (
        "tv_21_wave13_sext_zext_i32_icmp_narrow",
        "ext_icmp",
        "-O3",
        """module "tv_ext_icmp"
fn @ext_icmp(i32, i32) -> (i64) cc(c) {
entry(i32 %a, i32 %b):
    %sa = sext.i64 %a
    %sb = sext.i64 %b
    %c1 = icmp.slt.i1 %sa, %sb
    %za = zext.i64 %a
    %zb = zext.i64 %b
    %c2 = icmp.ult.i1 %za, %zb
    %z1 = zext.i64 %c1
    %z2 = zext.i64 %c2
    %r = add.wrap.i64 %z1, %z2
    ret %r
}
""",
    ),
    (
        "tv_22_wave13_slot_bitcast_roundtrip_mem2reg",
        "slot_bc_rt",
        "-O3",
        """module "tv_slot_bc_rt"
fn @slot_bc_rt(i32) -> (i32) cc(c) {
entry(i32 %x):
    %s = stack_slot.ptr<as0> 4, align 4
    %iv = bitcast.i64 %s
    %p1 = bitcast.ptr<as0> %iv
    store %p1, %x, align 4
    %p2 = bitcast.ptr<as0> %iv
    %v = load.i32 %p2, align 4
    %c7 = const.i32 7
    %r = add.wrap.i32 %v, %c7
    ret %r
}
""",
    ),
    (
        "tv_23_wave13_short_circuit_select_fold",
        "sc_sel",
        "-O3",
        """module "tv_sc_sel"
fn @sc_sel(i32, i32, i32) -> (i32) cc(c) {
entry(i32 %a, i32 %b, i32 %c):
    %c0 = const.i32 0
    %k1 = icmp.slt.i1 %a, %b
    %z1 = zext.i64 %k1
    br %k1, bb1(), bb2(%z1)
bb1():
    %k2 = icmp.slt.i1 %b, %c
    %z2 = zext.i64 %k2
    jmp bb2(%z2)
bb2(i64 %flag):
    %z0 = const.i64 0
    %nz = icmp.ne.i1 %z0, %flag
    %res = select.i32 %nz, %c, %a
    ret %res
}
""",
    ),
    (
        "tv_24_wave14_bool_select_and_range_fold",
        "is_digit",
        "-O3",
        """module "tv_w14_rng"
fn @is_digit(i32) -> (i32) cc(c) {
entry(i32 %c):
    %c48 = const.i32 48
    %c57 = const.i32 57
    %c0 = const.i32 0
    %ge = icmp.sge.i1 %c, %c48
    %le = icmp.sle.i1 %c, %c57
    %zle = zext.i32 %le
    %sel = select.i32 %ge, %zle, %c0
    ret %sel
}
""",
    ),
    (
        "tv_25_wave14_dual_range_ascii_alpha_fold",
        "is_alpha",
        "-O3",
        """module "tv_w14_alpha"
fn @is_alpha(i32) -> (i32) cc(c) {
entry(i32 %c):
    %cA = const.i32 65
    %cZ = const.i32 90
    %ca = const.i32 97
    %cz = const.i32 122
    %geA = icmp.sge.i1 %c, %cA
    %leZ = icmp.sle.i1 %c, %cZ
    %up = and.i1 %geA, %leZ
    %gea = icmp.sge.i1 %c, %ca
    %lez = icmp.sle.i1 %c, %cz
    %lo = and.i1 %gea, %lez
    %ok = or.i1 %up, %lo
    %r = zext.i32 %ok
    ret %r
}
""",
    ),
    (
        "tv_26_wave14_ws_bitmask_membership",
        "is_ws",
        "-O3",
        """module "tv_w14_ws"
fn @is_ws(i32) -> (i32) cc(c) {
entry(i32 %c):
    %c32 = const.i32 32
    %c9 = const.i32 9
    %c10 = const.i32 10
    %c13 = const.i32 13
    %e0 = icmp.eq.i1 %c, %c32
    %e1 = icmp.eq.i1 %c, %c9
    %e2 = icmp.eq.i1 %c, %c10
    %e3 = icmp.eq.i1 %c, %c13
    %o0 = or.i1 %e0, %e1
    %o1 = or.i1 %o0, %e2
    %o2 = or.i1 %o1, %e3
    %r = zext.i32 %o2
    ret %r
}
""",
    ),
    (
        "tv_27_wave14_known_cond_and_dyn_load_fwd",
        "known_cond_fwd",
        "-O3",
        """module "tv_w14_kc"
fn @known_cond_fwd(ptr<as0>, i64, i64) -> (i64) cc(c) {
entry(ptr<as0> %p, i64 %idx, i64 %v):
    %c0 = const.i64 0
    %gt = icmp.sgt.i1 %v, %c0
    br %gt, b1(), b2()
b1():
    br %gt, b3(), b2()
b3():
    %c3 = const.i64 3
    %off = shl.i64 %idx, %c3
    %ep = ptr_add.ptr<as0> %p, %off
    store %ep, %v, align 8
    %ld = load.i64 %ep, align 8
    ret %ld
b2():
    ret %c0
}
""",
    ),
    (
        "tv_29_wave15b_sroa_mixed_struct",
        "sroa_slice_hdr",
        "-O2",
        """module "tv_w15b_sroa"
fn @sroa_slice_hdr(i64, i32, i16, i8) -> (i64) cc(c) {
entry(i64 %p, i32 %len, i16 %tag, i8 %fl):
    %s = stack_slot.ptr<as0> 16, align 8
    %o8 = const.i64 8
    %o12 = const.i64 12
    %o14 = const.i64 14
    %p8 = ptr_add.ptr<as0> %s, %o8
    %p12 = ptr_add.ptr<as0> %s, %o12
    %p14 = ptr_add.ptr<as0> %s, %o14
    store %s, %p, align 8
    store %p8, %len, align 4
    store %p12, %tag, align 2
    store %p14, %fl, align 1
    %lp = load.i64 %s, align 8
    %ll = load.i32 %p8, align 4
    %lt = load.i16 %p12, align 2
    %lf = load.i8 %p14, align 1
    %ll64 = zext.i64 %ll
    %lt64 = zext.i64 %lt
    %lf64 = zext.i64 %lf
    %a = add.wrap.i64 %lp, %ll64
    %b = add.wrap.i64 %a, %lt64
    %c = add.wrap.i64 %b, %lf64
    ret %c
}
""",
    ),
    (
        "tv_30_wave15b_switch_mem2reg_and_i32_chain",
        "sw_mem2reg",
        "-O2",
        """module "tv_w15b_sw_m2r"
fn @sw_mem2reg(i32, i64) -> (i64) cc(c) {
entry(i32 %op, i64 %x):
    %acc = stack_slot.ptr<as0> 8, align 8
    store %acc, %x, align 8
    %c0 = const.i32 0
    %e0 = icmp.eq.i1 %op, %c0
    br %e0, arm0(), chk1()
chk1():
    %c1 = const.i32 1
    %e1 = icmp.eq.i1 %op, %c1
    br %e1, arm1(), chk2()
chk2():
    %c2 = const.i32 2
    %e2 = icmp.eq.i1 %op, %c2
    br %e2, arm2(), chk3()
chk3():
    %c3 = const.i32 3
    %e3 = icmp.eq.i1 %op, %c3
    br %e3, arm3(), arm_def()
arm0():
    %v0 = load.i64 %acc, align 8
    %k1 = const.i64 11
    %n0 = add.wrap.i64 %v0, %k1
    store %acc, %n0, align 8
    jmp done()
arm1():
    %v1 = load.i64 %acc, align 8
    %k2 = const.i64 22
    %n1 = xor.i64 %v1, %k2
    store %acc, %n1, align 8
    jmp done()
arm2():
    %v2 = load.i64 %acc, align 8
    %k3 = const.i64 33
    %n2 = sub.wrap.i64 %v2, %k3
    store %acc, %n2, align 8
    jmp done()
arm3():
    %v3 = load.i64 %acc, align 8
    %k4 = const.i64 44
    %n3 = add.wrap.i64 %v3, %k4
    store %acc, %n3, align 8
    jmp done()
arm_def():
    jmp done()
done():
    %r = load.i64 %acc, align 8
    ret %r
}
""",
    ),
    (
        "tv_31_wave15b_nil_bitcast_zero_cmp",
        "nil_check",
        "-O2",
        """module "tv_w15b_nil"
fn @nil_check(ptr<as0>, i64) -> (i64) cc(c) {
entry(ptr<as0> %p, i64 %x):
    %z = const.i64 0
    %nil = bitcast.ptr<as0> %z
    %is_nil = icmp.eq.i1 %p, %nil
    br %is_nil, t_blk(), f_blk()
t_blk():
    %k1 = const.i64 7
    ret %k1
f_blk():
    %k2 = const.i64 1
    %r = add.wrap.i64 %x, %k2
    ret %r
}
""",
    ),
    (
        "tv_32_wave20_select_i1_range_fold",
        "in_opcode_range",
        "-O3",
        """module "tv_w20_sel1"
fn @in_opcode_range(i32) -> (i64) cc(c) {
entry(i32 %op):
    %lo = const.i32 69
    %hi = const.i32 196
    %f = const.i1 0
    %ge = icmp.uge.i1 %op, %lo
    %le = icmp.ule.i1 %op, %hi
    %both = select.i1 %ge, %le, %f
    %res = zext.i64 %both
    ret %res
}
""",
    ),
    (
        "tv_33_wave20_pre_escape_slot_dse",
        "pre_esc_dse",
        "-O3",
        """module "tv_w20_dse"
fn @pre_esc_dse(ptr<as0>, i1, i64, i64) -> (i64) cc(c) {
entry(ptr<as0> %out, i1 %c, i64 %a, i64 %b):
    %s = stack_slot.ptr<as0> 16, align 8
    %z = const.i64 0
    %c8 = const.i64 8
    %p8 = ptr_add.ptr<as0> %s, %c8
    store %s, %z, align 8
    store %p8, %z, align 8
    br %c, left(), right()
left():
    store %s, %a, align 8
    store %p8, %b, align 8
    jmp join()
right():
    store %s, %b, align 8
    store %p8, %a, align 8
    jmp join()
join():
    store %out, %s, align 8
    %r0 = load.i64 %s, align 8
    %r1 = load.i64 %p8, align 8
    %sum = add.wrap.i64 %r0, %r1
    ret %sum
}
""",
    ),
    (
        "tv_34_wave20_dead_slot_load_and_npred_fwd",
        "npred_fwd",
        "-O3",
        """module "tv_w20_npred"
fn @npred_fwd(ptr<as0>, i32, i64) -> (i64) cc(c) {
entry(ptr<as0> %out, i32 %k, i64 %x):
    %s = stack_slot.ptr<as0> 16, align 8
    %c8 = const.i64 8
    %p8 = ptr_add.ptr<as0> %s, %c8
    store %s, %x, align 8
    %dead = load.i64 %p8, align 8
    switch %k, def(), [0 => a0(), 1 => a1(), 2 => a2()]
a0():
    %c1 = const.i64 1
    %r0 = add.wrap.i64 %x, %c1
    jmp join(%r0)
a1():
    %c2 = const.i64 2
    %r1 = add.wrap.i64 %x, %c2
    jmp join(%r1)
a2():
    %c3 = const.i64 3
    %r2 = add.wrap.i64 %x, %c3
    jmp join(%r2)
def():
    jmp join(%x)
join(i64 %acc):
    %ld = load.i64 %s, align 8
    store %out, %s, align 8
    %res = add.wrap.i64 %acc, %ld
    ret %res
}
""",
    ),
    (
        "tv_35_wave20_p03_select_i1_poison_preserve",
        "sel_poison",
        "-O3",
        """module "tv_w20_p03"
fn @sel_poison(i1) -> (i64) cc(c) {
entry(i1 %c):
    %t = const.i1 1
    %p = poison.i1
    %r = select.i1 %c, %t, %p
    br %r, yes(), no()
yes():
    %c42 = const.i64 42
    ret %c42
no():
    %c7 = const.i64 7
    ret %c7
}
""",
    ),
    (
        "tv_36_wave20_p11_narrow_ptr_add_i8_neg1",
        "narrow_off",
        "-O3",
        """module "tv_w20_p11"
fn @narrow_off(i1, i8, i8) -> (i64) cc(c) {
entry(i1 %c, i8 %v0, i8 %v1):
    %s = stack_slot.ptr<as0> 512, align 8
    %c1 = const.i64 1
    %c256 = const.i64 256
    %p256 = ptr_add.ptr<as0> %s, %c256
    store %s, %v0, align 1
    store %p256, %v1, align 1
    %p1 = ptr_add.ptr<as0> %s, %c1
    %neg1 = const.i8 255
    %p0 = ptr_add.ptr<as0> %p1, %neg1
    br %c, arm0(), arm1()
arm0():
    %a = load.i8 %p0, align 1
    %za = zext.i64 %a
    %k1 = const.i64 10
    %ra = add.wrap.i64 %za, %k1
    ret %ra
arm1():
    %b = load.i8 %p0, align 1
    %zb = zext.i64 %b
    %k2 = const.i64 20
    %rb = add.wrap.i64 %zb, %k2
    ret %rb
}
""",
    ),
    (
        "tv_40_wave20_p03_select_i1_param_poison_preserve",
        "sel_param_poison",
        "-O3",
        """module "tv_w20_p03_param"
fn @sel_param_poison(i1, i1) -> (i64) cc(c) {
entry(i1 %c, i1 %x):
    %t = const.i1 1
    %r = select.i1 %c, %t, %x
    br %r, yes(), no()
yes():
    %c42 = const.i64 42
    ret %c42
no():
    %c7 = const.i64 7
    ret %c7
}
""",
    ),
    (
        "tv_41_wave20_p11_ptr_add_i8_100_plus_100",
        "reassoc_i8_200",
        "-O3",
        """module "tv_w20_p11_i8_200"
fn @reassoc_i8_200(i8, i8) -> (i64) cc(c) {
entry(i8 %v0, i8 %v200):
    %s = stack_slot.ptr<as0> 256, align 8
    %c200 = const.i64 200
    %p200 = ptr_add.ptr<as0> %s, %c200
    store %s, %v0, align 1
    store %p200, %v200, align 1
    %c100a = const.i8 100
    %c100b = const.i8 100
    %p100 = ptr_add.ptr<as0> %s, %c100a
    %p_end = ptr_add.ptr<as0> %p100, %c100b
    %ld = load.i8 %p_end, align 1
    %res = zext.i64 %ld
    ret %res
}
""",
    ),
    (
        "tv_42_wave20_r3_dual_range_sub_nuw_poison",
        "dual_range_nuw",
        "-O3",
        """module "tv_w20_r3_nuw"
fn @dual_range_nuw(i32) -> (i64) cc(c) {
entry(i32 %x):
    %c65 = const.i32 65
    %c97 = const.i32 97
    %c25 = const.i32 25
    %t = const.i1 1
    %s1 = sub.nuw.i32 %x, %c65
    %s2 = sub.wrap.i32 %x, %c97
    %c = icmp.ule.i1 %s1, %c25
    %d = icmp.ule.i1 %s2, %c25
    %r = select.i1 %c, %t, %d
    %res = zext.i64 %r
    ret %res
}
""",
    ),
    (
        "tv_43_wave21_p06_ptr_add_wrap_preserve",
        "ptr_add_wrap_cmp",
        "-O3",
        """module "tv_w21_p06"
fn @ptr_add_wrap_cmp(ptr<as0>) -> (i64) cc(c) {
entry(ptr<as0> %p):
    %z = const.i64 0
    %nil = bitcast.ptr<as0> %z
    %c0 = icmp.eq.i1 %p, %nil
    br %c0, is_null(), non_null()
is_null():
    %c9 = const.i64 9
    ret %c9
non_null():
    %c1 = const.i64 1
    %q = ptr_add.ptr<as0> %p, %c1
    %c1b = icmp.eq.i1 %q, %nil
    %r = zext.i64 %c1b
    ret %r
}
""",
    ),
    (
        "tv_44_wave21_def155_rotr32_fusion",
        "rotr32_fuse",
        "-O3",
        """module "tv_w21_rotr32"
fn @rotr32_fuse(i32) -> (i32) cc(c) {
entry(i32 %x):
    %c7 = const.i32 7
    %c25 = const.i32 25
    %lo = lshr.i32 %x, %c7
    %hi = shl.i32 %x, %c25
    %r = or.i32 %lo, %hi
    ret %r
}
""",
    ),
    (
        "tv_45_wave21_def155_rotr64_fusion",
        "rotr64_fuse",
        "-O3",
        """module "tv_w21_rotr64"
fn @rotr64_fuse(i64) -> (i64) cc(c) {
entry(i64 %x):
    %c13 = const.i64 13
    %c51 = const.i64 51
    %hi = shl.i64 %x, %c51
    %lo = lshr.i64 %x, %c13
    %r = add.wrap.i64 %hi, %lo
    ret %r
}
""",
    ),
    (
        "tv_46_k7_p0_short_circuit_range_const_edge",
        "sc_range_const",
        "-O2",
        """module "tv_k7_p0_sc"
fn @sc_range_const(i32, i32) -> (i32) cc(c) {
bb0(i32 %x, i32 %y):
    %c10 = const.i32 10
    %g1 = icmp.uge.i1 %y, %c10
    br %g1, bb1(), bb2()
bb1():
    %c20 = const.i32 20
    %l1 = icmp.ule.i1 %y, %c20
    br %l1, bb_early(), bb2()
bb_early():
    %r0 = const.i32 99
    ret %r0
bb2():
    %c30 = const.i32 30
    %g2 = icmp.uge.i1 %y, %c30
    br %g2, bb3(), bb4()
bb3():
    %c40 = const.i32 40
    %l2 = icmp.ule.i1 %y, %c40
    br %l2, bb_early(), bb4()
bb4():
    %c50 = const.i32 50
    %g3 = icmp.uge.i1 %y, %c50
    br %g3, bb5(), bb6()
bb5():
    %c60 = const.i32 60
    %l3 = icmp.ule.i1 %y, %c60
    br %l3, bb_early(), bb6()
bb6():
    %c70 = const.i32 70
    %g4 = icmp.uge.i1 %y, %c70
    br %g4, bb7a(), bb8()
bb7a():
    %c75 = const.i32 75
    %l4 = icmp.ule.i1 %y, %c75
    br %l4, bb_early(), bb8()
bb8():
    %c77 = const.i32 77
    %is77 = icmp.eq.i1 %y, %c77
    br %is77, bb_early(), bb9()
bb9():
    %c80 = const.i32 80
    %a1 = icmp.uge.i1 %x, %c80
    br %a1, bb10(), bb12()
bb10():
    %c90 = const.i32 90
    %a2 = icmp.ule.i1 %x, %c90
    %pad = const.i32 0
    %one1 = const.i1 1
    br %a2, bb13(%one1), bb12()
bb12():
    %c172 = const.i32 172
    %e1 = icmp.eq.i1 %x, %c172
    jmp bb13(%e1)
bb13(i1 %res):
    %z = zext.i32 %res
    ret %z
}
""",
    ),
    (
        "tv_47_k7_p0_dual_range_const_edge",
        "dual_range_const",
        "-O2",
        """module "tv_k7_p0_dual"
fn @dual_range_const(i32) -> (i32) cc(c) {
bb0(i32 %x):
    %c65 = const.i32 65
    %d1 = sub.wrap.i32 %x, %c65
    %c25 = const.i32 25
    %r1 = icmp.ule.i1 %d1, %c25
    %t1 = const.i32 1
    br %r1, bb_m(%t1), bb1()
bb1():
    %c97 = const.i32 97
    %d2 = sub.wrap.i32 %x, %c97
    %c25b = const.i32 25
    %r2 = icmp.ule.i1 %d2, %c25b
    %f0 = const.i32 0
    br %r2, bb_m(%t1), bb_m(%f0)
bb_m(i32 %res):
    ret %res
}
""",
    ),
    (
        "tv_48_k7_5ret_diamond_csel",
        "diamond_5val",
        "-O2",
        """module "tv_k7_5val"
fn @diamond_5val(i64, i64) -> (i64) cc(c) {
bb0(i64 %x, i64 %y):
    %xf = freeze.i64 %x
    %z0 = const.i64 0
    %neg = icmp.slt.i1 %xf, %z0
    br %neg, bb_err(), bb_ok()
bb_err():
    %e0 = const.i64 0
    %e1 = const.i64 0
    %e2 = const.i64 0
    %k11 = const.i64 11
    %etab = add.wrap.i64 %y, %k11
    %k19 = const.i64 19
    %eval = xor.i64 %y, %k19
    jmp bb_m(%e0, %e1, %e2, %etab, %eval)
bb_ok():
    %k1 = const.i64 1
    %a0 = add.wrap.i64 %xf, %k1
    %k3 = const.i64 3
    %a1 = sub.wrap.i64 %xf, %k3
    %k7 = const.i64 7
    %a2 = xor.i64 %xf, %k7
    %n0 = const.i64 0
    %n1 = const.i64 0
    jmp bb_m(%a0, %a1, %a2, %n0, %n1)
bb_m(i64 %r0, i64 %r1, i64 %r2, i64 %r3, i64 %r4):
    %s0 = xor.i64 %r0, %r1
    %s1 = xor.i64 %r2, %r3
    %s2 = add.wrap.i64 %s0, %s1
    %out = add.wrap.i64 %s2, %r4
    ret %out
}
""",
    ),
    (
        "tv_49_k7_r1_nonforward_ssa_5val_diamond",
        "def_after_host",
        "-O2",
        """module "tv_k7_r1_nonfwd_diamond"
fn @def_after_host(i64, i64) -> (i64) cc(c) {
entry(i64 %x, i64 %y):
    %xf = freeze.i64 %x
    jmp def()
host():
    %z0 = const.i64 0
    %neg = icmp.slt.i1 %xf, %z0
    br %neg, bb_t(), bb_f()
def():
    %d = add.wrap.i64 %y, %xf
    jmp host()
bb_t():
    %v = xor.i64 %d, %y
    %e0 = const.i64 0
    %e1 = const.i64 0
    %e2 = const.i64 0
    %e3 = const.i64 0
    jmp merge(%v, %e0, %e1, %e2, %e3)
bb_f():
    %k1 = const.i64 1
    %a0 = add.wrap.i64 %d, %k1
    %a1 = sub.wrap.i64 %d, %k1
    %n0 = const.i64 0
    %n1 = const.i64 0
    %n2 = const.i64 0
    jmp merge(%a0, %a1, %n0, %n1, %n2)
merge(i64 %r0, i64 %r1, i64 %r2, i64 %r3, i64 %r4):
    %s0 = add.wrap.i64 %r0, %r1
    %s1 = add.wrap.i64 %r2, %r3
    %s2 = add.wrap.i64 %s0, %s1
    %out = add.wrap.i64 %s2, %r4
    ret %out
}
""",
    ),
    (
        "tv_50_k7_r1_nonforward_ssa_jump_thread",
        "edge",
        "-O2",
        """module "tv_k7_r1_nonfwd_edge"
fn @edge(i1, i64) -> (i64) cc(c) {
entry(i1 %c, i64 %x):
    jmp def()
host():
    br %c, pass(), out(%x)
def():
    %d = add.wrap.i64 %x, %x
    jmp host()
pass():
    jmp out(%d)
out(i64 %ans):
    ret %ans
}
""",
    ),
    (
        "tv_51_k7_r1_unsigned_range_neg1_to_10",
        "bounded",
        "-O2",
        """module "tv_k7_r1_u64_neg1"
fn @bounded(i64) -> (i32) cc(c) {
entry(i64 %x):
    %lo = const.i64 -1
    %c1 = icmp.uge.i1 %x, %lo
    br %c1, second(), fail()
second():
    %hi = const.i64 10
    %c2 = icmp.ule.i1 %x, %hi
    %t = const.i32 1
    br %c2, merge(%t), fail()
fail():
    %z = const.i32 0
    jmp merge(%z)
merge(i32 %res):
    ret %res
}
""",
    ),
    (
        "tv_52_k7_r1_range_b2_trapping_ovf_preserve",
        "bounded_ovf",
        "-O2",
        """module "tv_k7_r1_ovf_b2"
fn @bounded_ovf(i64) -> (i32) cc(c) {
entry(i64 %x):
    %lo = const.i64 0
    %c1 = icmp.sge.i1 %x, %lo
    br %c1, second(), fail()
second():
    %one = const.i64 1
    %unused = add.ovf.i64 %x, %one
    %hi = const.i64 10
    %c2 = icmp.sle.i1 %x, %hi
    %t = const.i32 1
    br %c2, merge(%t), fail()
fail():
    %z = const.i32 0
    jmp merge(%z)
merge(i32 %res):
    ret %res
}
""",
    ),
    (
        "tv_53_k8_correlated_branch_thread_map_iter",
        "iter_step",
        "-O3",
        """module "tv_k8_corr_iter"
fn @iter_step(ptr<as0>, ptr<as0>, i64) -> (i64) cc(c) {
entry(ptr<as0> %kp, ptr<as0> %vp, i64 %acc):
    %z = const.i64 0
    %nil = bitcast.ptr<as0> %z
    %ok = icmp.ne.i1 %kp, %nil
    br %ok, load_kv(), join(%z, %z)
load_kv():
    %k = load.i64 %kp, align 8
    %v = load.i64 %vp, align 8
    jmp join(%k, %v)
join(i64 %jk, i64 %jv):
    %done = icmp.eq.i1 %kp, %nil
    br %done, exit(), body()
body():
    %x = xor.i64 %jk, %jv
    %s = add.wrap.i64 %acc, %x
    ret %s
exit():
    ret %acc
}
""",
    ),
    (
        "tv_54_k8_correlated_branch_thread_map_ok",
        "lookup_add",
        "-O3",
        """module "tv_k8_corr_ok"
fn @lookup_add(ptr<as0>, i1, i64) -> (i64) cc(c) {
entry(ptr<as0> %p, i1 %ok, i64 %acc):
    %z = const.i64 0
    br %ok, hit(), join(%z)
hit():
    %v = load.i64 %p, align 8
    jmp join(%v)
join(i64 %jv):
    br %ok, add_v(), done(%acc)
add_v():
    %s = add.wrap.i64 %acc, %jv
    jmp done(%s)
done(i64 %res):
    ret %res
}
""",
    ),
    (
        "tv_55_k8_dom_cvp_nested_branch_elim",
        "dom_nil_guard",
        "-O3",
        """module "tv_k8_dom_cvp"
fn @dom_nil_guard(ptr<as0>, i64) -> (i64) cc(c) {
bb0(ptr<as0> %p, i64 %n):
    %z = const.i64 0
    %nil = bitcast.ptr<as0> %z
    %is_nil = icmp.eq.i1 %p, %nil
    br %is_nil, bb_fail(), bb_mid()
bb_mid():
    %c1 = const.i64 1
    %v = load.i64 %p, align 8
    %gt = icmp.sgt.i1 %n, %z
    br %gt, bb_inner(%v), bb_ret(%v)
bb_inner(i64 %acc):
    %is_nil2 = icmp.eq.i1 %p, %nil
    br %is_nil2, bb_fail(), bb_use(%acc)
bb_use(i64 %a2):
    %r = add.wrap.i64 %a2, %n
    jmp bb_ret(%r)
bb_ret(i64 %out):
    ret %out
bb_fail():
    %m1 = const.i64 -1
    ret %m1
}
""",
    ),
    (
        "tv_56_k8_single_bit_and_icmp_zero",
        "ctrl_bit7",
        "-O3",
        """module "tv_k8_bit7"
fn @ctrl_bit7(i8, i64, i64) -> (i64) cc(c) {
bb0(i8 %b, i64 %a, i64 %c):
    %m = const.i8 128
    %t = and.i8 %b, %m
    %eq = icmp.eq.i1 %t, %m
    br %eq, bb1(), bb2()
bb1():
    ret %a
bb2():
    ret %c
}
""",
    ),
    (
        "tv_57_k8_atomic_load_5ret_non_poison_csel",
        "atomic_5ret",
        "-O3",
        """module "tv_k8_atomic_5ret"
fn @atomic_5ret(ptr<as0>, i64) -> (i64, i64, i64, i64, i64) cc(c) {
bb0(ptr<as0> %p, i64 %x):
    %flag = atomic_load.acquire.i64 %p
    %z = const.i64 0
    %nz = icmp.ne.i1 %flag, %z
    br %nz, bb_err(), bb_ok()
bb_ok():
    %c1 = const.i64 1
    %c2 = const.i64 2
    %c3 = const.i64 3
    %r0 = add.wrap.i64 %x, %c1
    %r1 = add.wrap.i64 %x, %c2
    %r2 = xor.i64 %x, %c3
    ret %r0, %r1, %r2, %z, %z
bb_err():
    %e1 = const.i64 99
    ret %z, %z, %z, %flag, %e1
}
""",
    ),
    (
        "tv_58_k8_poison_param_5ret_not_csel",
        "param_5ret",
        "-O3",
        """module "tv_k8_param_5ret"
fn @param_5ret(i64, i64) -> (i64, i64, i64, i64, i64) cc(c) {
bb0(i64 %flag, i64 %x):
    %z = const.i64 0
    %nz = icmp.ne.i1 %flag, %z
    br %nz, bb_err(), bb_ok()
bb_ok():
    %c1 = const.i64 1
    %r0 = add.wrap.i64 %x, %c1
    ret %r0, %x, %c1, %z, %z
bb_err():
    %e1 = const.i64 99
    ret %z, %z, %z, %flag, %e1
}
""",
    ),
]

# Pass-specific structural assertions proving the targeted Wave 20/21 transformation actually fired
# (not vacuously subsumed by an earlier pass!).
LIVE_TV_IR_CHECKS = {
    "tv_32_wave20_select_i1_range_fold": (["icmp.ule.i1"], ["select.i1"]),
    "tv_33_wave20_pre_escape_slot_dse": (["store %"], []),
    "tv_34_wave20_dead_slot_load_and_npred_fwd": (["stack_slot.ptr<as0>", "store %v0, %v3"], ["load.i64"]),
    "tv_35_wave20_p03_select_i1_poison_preserve": (["select.i1"], ["or.i1"]),
    "tv_40_wave20_p03_select_i1_param_poison_preserve": (["select.i1"], ["or.i1"]),
    "tv_42_wave20_r3_dual_range_sub_nuw_poison": (["sub.nuw.i32"], []),
    "tv_43_wave21_p06_ptr_add_wrap_preserve": (["icmp.eq.i1"], []),
    "tv_44_wave21_def155_rotr32_fusion": (["intrin.rotr.i32"], ["lshr.i32", "shl.i32"]),
    "tv_45_wave21_def155_rotr64_fusion": (["intrin.rotr.i64"], ["lshr.i64", "shl.i64"]),
    "tv_46_k7_p0_short_circuit_range_const_edge": (["sub.wrap.i32", "icmp.ule.i1", "const.i1 1"], []),
    "tv_47_k7_p0_dual_range_const_edge": (["or.i32", "sub.wrap.i32", "icmp.ule.i1"], []),
    "tv_48_k7_5ret_diamond_csel": (["select.i64"], ["br %"]),
    "tv_52_k7_r1_range_b2_trapping_ovf_preserve": (["add.ovf.i64"], []),
    "tv_53_k8_correlated_branch_thread_map_iter": (["icmp.ne.i1"], ["icmp.eq.i1"]),
    "tv_54_k8_correlated_branch_thread_map_ok": (["add.wrap.i64"], []),
    "tv_55_k8_dom_cvp_nested_branch_elim": (["add.wrap.i64"], []),
    "tv_56_k8_single_bit_and_icmp_zero": (["icmp.ne.i1", "const.i8 0"], ["icmp.eq.i1"]),
    "tv_57_k8_atomic_load_5ret_non_poison_csel": (["select.i64"], ["br %"]),
    "tv_58_k8_poison_param_5ret_not_csel": (["br %"], ["select.i64"]),
}

# Exact conditional-branch (`br %`) count reduction checks `(before_br, after_br)` proving CFG
# threading / Dom-CVP actually eliminated branches (non-vacuous under `kova fmt` block renaming!).
LIVE_TV_BR_COUNTS = {
    "tv_54_k8_correlated_branch_thread_map_ok": (2, 1),
    "tv_55_k8_dom_cvp_nested_branch_elim": (3, 2),
}

PAIR_TV_CASES = [
    (
        "tv_08_narrow_load_store_fusion_pair",
        "fuse_u16",
        False,
        """module "tv_fuse_b"
fn @fuse_u16(ptr<as0>, i64) -> (i64) cc(c) {
entry(ptr<as0> %p, i64 %v):
    %b0 = trunc.i8 %v
    %c8 = const.i64 8
    %hi = lshr.i64 %v, %c8
    %b1 = trunc.i8 %hi
    %c1 = const.i64 1
    %p1 = ptr_add.ptr<as0> %p, %c1
    store %p, %b0, align 1
    store %p1, %b1, align 1
    %r0 = load.i8 %p, align 1
    %r1 = load.i8 %p1, align 1
    %z0 = zext.i64 %r0
    %z1 = zext.i64 %r1
    %s1 = shl.i64 %z1, %c8
    %res = or.i64 %z0, %s1
    ret %res
}
""",
        """module "tv_fuse_a"
fn @fuse_u16(ptr<as0>, i64) -> (i64) cc(c) {
entry(ptr<as0> %p, i64 %v):
    %w = trunc.i16 %v
    store %p, %w, align 2
    %r = load.i16 %p, align 2
    %res = zext.i64 %r
    ret %res
}
""",
    ),
    (
        "tv_09_neg_ctrl_bitcast_miscompile",
        "bc_alias",
        True,
        """module "tv_bc_neg_b"
fn @bc_alias() -> (i64) cc(c) {
entry():
    %s = stack_slot.ptr<as0> 8, align 8
    %z = const.i64 0
    store %s, %z, align 8
    %iv = bitcast.i64 %s
    %p = bitcast.ptr<as0> %iv
    %v = const.i64 12345
    store %p, %v, align 8
    %r = load.i64 %s, align 8
    ret %r
}
""",
        """module "tv_bc_neg_a"
fn @bc_alias() -> (i64) cc(c) {
entry():
    %z = const.i64 0
    ret %z
}
""",
    ),
    (
        "tv_11_neg_ctrl_atomic_rmw_drop",
        "rmw_drop",
        True,
        """module "tv_rmw_neg_b"
fn @rmw_drop(ptr<as0>, i64) -> (i64) cc(c) {
entry(ptr<as0> %p, i64 %v):
    %old = atomic_or.seq_cst.i64 %p, %v
    ret %old
}
""",
        """module "tv_rmw_neg_a"
fn @rmw_drop(ptr<as0>, i64) -> (i64) cc(c) {
entry(ptr<as0> %p, i64 %v):
    %old = atomic_load.seq_cst.i64 %p
    ret %old
}
""",
    ),
    (
        "tv_13_neg_ctrl_volatile_cse_refuted",
        "vol_cse",
        True,
        """module "tv_vol_cse_b"
fn @vol_cse(ptr<as0>) -> (i64) cc(c) {
entry(ptr<as0> %p):
    %a = load.volatile.i64 %p, align 8
    %b = load.volatile.i64 %p, align 8
    %s = add.wrap.i64 %a, %b
    ret %s
}
""",
        """module "tv_vol_cse_a"
fn @vol_cse(ptr<as0>) -> (i64) cc(c) {
entry(ptr<as0> %p):
    %a = load.volatile.i64 %p, align 8
    %s = add.wrap.i64 %a, %a
    ret %s
}
""",
    ),
    (
        "tv_14_neg_ctrl_volatile_dse_refuted",
        "vol_dse",
        True,
        """module "tv_vol_dse_b"
fn @vol_dse(ptr<as0>, i64, i64) -> (i64) cc(c) {
entry(ptr<as0> %p, i64 %a, i64 %b):
    store.volatile %p, %a, align 8
    store.volatile %p, %b, align 8
    ret %b
}
""",
        """module "tv_vol_dse_a"
fn @vol_dse(ptr<as0>, i64, i64) -> (i64) cc(c) {
entry(ptr<as0> %p, i64 %a, i64 %b):
    store.volatile %p, %b, align 8
    ret %b
}
""",
    ),
    (
        "tv_28_wave14_memcmp5_overlap_xor_eq_pair",
        "eq5",
        False,
        """module "tv_eq5_b"
fn @eq5(ptr<as0>, ptr<as0>) -> (i64) cc(c) {
entry(ptr<as0> %p, ptr<as0> %q):
    %c1 = const.i64 1
    %c2 = const.i64 2
    %c3 = const.i64 3
    %c4 = const.i64 4
    %p1 = ptr_add.ptr<as0> %p, %c1
    %p2 = ptr_add.ptr<as0> %p, %c2
    %p3 = ptr_add.ptr<as0> %p, %c3
    %p4 = ptr_add.ptr<as0> %p, %c4
    %q1 = ptr_add.ptr<as0> %q, %c1
    %q2 = ptr_add.ptr<as0> %q, %c2
    %q3 = ptr_add.ptr<as0> %q, %c3
    %q4 = ptr_add.ptr<as0> %q, %c4
    %a0 = load.i8 %p, align 1
    %b0 = load.i8 %q, align 1
    %a1 = load.i8 %p1, align 1
    %b1 = load.i8 %q1, align 1
    %a2 = load.i8 %p2, align 1
    %b2 = load.i8 %q2, align 1
    %a3 = load.i8 %p3, align 1
    %b3 = load.i8 %q3, align 1
    %a4 = load.i8 %p4, align 1
    %b4 = load.i8 %q4, align 1
    %e0 = icmp.eq.i1 %a0, %b0
    %e1 = icmp.eq.i1 %a1, %b1
    %e2 = icmp.eq.i1 %a2, %b2
    %e3 = icmp.eq.i1 %a3, %b3
    %e4 = icmp.eq.i1 %a4, %b4
    %x0 = and.i1 %e0, %e1
    %x1 = and.i1 %x0, %e2
    %x2 = and.i1 %x1, %e3
    %x3 = and.i1 %x2, %e4
    %r = zext.i64 %x3
    ret %r
}
""",
        """module "tv_eq5_a"
fn @eq5(ptr<as0>, ptr<as0>) -> (i64) cc(c) {
entry(ptr<as0> %p, ptr<as0> %q):
    %c1 = const.i64 1
    %c0 = const.i32 0
    %p1 = ptr_add.ptr<as0> %p, %c1
    %q1 = ptr_add.ptr<as0> %q, %c1
    %w0 = load.i32 %p, align 1
    %v0 = load.i32 %q, align 1
    %d0 = xor.i32 %w0, %v0
    %w1 = load.i32 %p1, align 1
    %v1 = load.i32 %q1, align 1
    %d1 = xor.i32 %w1, %v1
    %d = or.i32 %d0, %d1
    %eq = icmp.eq.i1 %d, %c0
    %r = zext.i64 %eq
    ret %r
}
""",
    ),
    (
        "tv_37_neg_ctrl_p03_select_i1_poison_to_or",
        "sel_p_neg",
        True,
        """module "tv_p03_b"
fn @sel_p_neg(i1) -> (i64) cc(c) {
entry(i1 %c):
    %t = const.i1 1
    %p = poison.i1
    %r = select.i1 %c, %t, %p
    br %r, yes(), no()
yes():
    %c42 = const.i64 42
    ret %c42
no():
    %c7 = const.i64 7
    ret %c7
}
""",
        """module "tv_p03_a"
fn @sel_p_neg(i1) -> (i64) cc(c) {
entry(i1 %c):
    %p = poison.i1
    %r = or.i1 %c, %p
    br %r, yes(), no()
yes():
    %c42 = const.i64 42
    ret %c42
no():
    %c7 = const.i64 7
    ret %c7
}
""",
    ),
    (
        "tv_38_neg_ctrl_p04_readonly_alias_dse",
        "ro_alias_dse",
        True,
        """module "tv_p04_b"
fn @ro_alias_dse(ptr<as0>) -> (i64) cc(c) {
entry(ptr<as0> %out):
    %s = stack_slot.ptr<as0> 8, align 8
    %iv = bitcast.i64 %s
    %p = bitcast.ptr<as0> %iv
    %c1 = const.i64 1
    %c2 = const.i64 2
    store %s, %c1, align 8
    %r = load.i64 %p, align 8
    store %s, %c2, align 8
    store %out, %s, align 8
    ret %r
}
""",
        """module "tv_p04_a"
fn @ro_alias_dse(ptr<as0>) -> (i64) cc(c) {
entry(ptr<as0> %out):
    %s = stack_slot.ptr<as0> 8, align 8
    %iv = bitcast.i64 %s
    %p = bitcast.ptr<as0> %iv
    %c2 = const.i64 2
    %r = load.i64 %p, align 8
    store %s, %c2, align 8
    store %out, %s, align 8
    ret %r
}
""",
    ),
    (
        "tv_39_neg_ctrl_p11_narrow_i8_255_as_pos255",
        "narrow_neg",
        True,
        """module "tv_p11_b"
fn @narrow_neg(i8, i8) -> (i64) cc(c) {
entry(i8 %v0, i8 %v1):
    %s = stack_slot.ptr<as0> 512, align 8
    %c1 = const.i64 1
    %c256 = const.i64 256
    %p256 = ptr_add.ptr<as0> %s, %c256
    store %s, %v0, align 1
    store %p256, %v1, align 1
    %p1 = ptr_add.ptr<as0> %s, %c1
    %neg1 = const.i8 255
    %p0 = ptr_add.ptr<as0> %p1, %neg1
    %a = load.i8 %p0, align 1
    %za = zext.i64 %a
    ret %za
}
""",
        """module "tv_p11_a"
fn @narrow_neg(i8, i8) -> (i64) cc(c) {
entry(i8 %v0, i8 %v1):
    %s = stack_slot.ptr<as0> 512, align 8
    %c256 = const.i64 256
    %p256 = ptr_add.ptr<as0> %s, %c256
    store %s, %v0, align 1
    store %p256, %v1, align 1
    %a = load.i8 %p256, align 1
    %za = zext.i64 %a
    ret %za
}
""",
    ),
]


def run_z3(z3: str, path: str, expect_sat: bool) -> str:
    zproc = subprocess.run([z3, "-smt2", path], capture_output=True, text=True, timeout=90)
    verdict = zproc.stdout.strip().splitlines()[0] if zproc.stdout.strip() else ""
    expected = "sat" if expect_sat else "unsat"
    if zproc.returncode != 0 or verdict != expected:
        raise RuntimeError(
            f"FAIL {os.path.basename(path)}: expected `{expected}`, got `{verdict}` (rc={zproc.returncode})\n"
            f"{zproc.stderr}"
        )
    return verdict


def main() -> int:
    kova = sys.argv[1] if len(sys.argv) > 1 else os.path.expanduser("~/.local/bin/kova")
    z3 = shutil.which("z3")
    if not z3:
        print("ERR: `z3` not found on PATH", file=sys.stderr)
        return 1

    total = 0
    with tempfile.TemporaryDirectory(prefix="kova_smt_") as tmp:
        # Part 1: Track B+ 64-bit rule obligations
        proc = subprocess.run([kova, "verify-rules", "--emit-smt", tmp], capture_output=True, text=True)
        if proc.returncode != 0:
            print(proc.stderr or proc.stdout, file=sys.stderr)
            return proc.returncode

        files = sorted(f for f in os.listdir(tmp) if f.endswith(".smt2"))
        if len(files) < 10:
            print(f"ERR: expected >= 10 .smt2 obligations, got {len(files)}", file=sys.stderr)
            return 1

        for fn in files:
            path = os.path.join(tmp, fn)
            expect_sat = "neg_ctrl" in fn
            run_z3(z3, path, expect_sat)
            tag = "NEG-CTRL REFUTED (sat)" if expect_sat else "PROVED 2^64 (unsat)"
            print(f"  [Z3 64-bit] {fn:<40} -> {tag}")
            total += 1

        # Part 2: Live multi-block + symbolic memory Alive2 translation validation
        for name, fn_name, opt_flag, kir_src in LIVE_TV_CASES:
            b_path = os.path.join(tmp, f"{name}_before.kir")
            a_path = os.path.join(tmp, f"{name}_after.kir")
            smt_path = os.path.join(tmp, f"{name}.smt2")
            with open(b_path, "w", encoding="utf-8") as f:
                f.write(kir_src)
            opt_p = subprocess.run([kova, "opt", b_path, opt_flag], capture_output=True, text=True)
            if opt_p.returncode != 0:
                print(f"FAIL kova opt {name}:\n{opt_p.stderr}", file=sys.stderr)
                return 2
            # Strip trailing summary comment lines starting with `;`? `kova opt` emits valid KIR + stats comment
            with open(a_path, "w", encoding="utf-8") as f:
                f.write(opt_p.stdout)
            if name in LIVE_TV_IR_CHECKS:
                must_have, must_not = LIVE_TV_IR_CHECKS[name]
                for pat in must_have:
                    if pat not in opt_p.stdout:
                        print(f"FAIL pass-specific IR check {name}: missing `{pat}` in:\n{opt_p.stdout}", file=sys.stderr)
                        return 2
                for pat in must_not:
                    if pat in opt_p.stdout:
                        print(f"FAIL pass-specific IR check {name}: forbidden `{pat}` still present in:\n{opt_p.stdout}", file=sys.stderr)
                        return 2
                if name == "tv_33_wave20_pre_escape_slot_dse":
                    # Entry block bb0 MUST have 0 stores after cross-block pre-escape slot_dse!
                    bb0_part = opt_p.stdout.split("bb1(")[0] if "bb1(" in opt_p.stdout else opt_p.stdout.split("bb1():")[0]
                    if "store " in bb0_part:
                        print(f"FAIL pass-specific IR check {name}: bb0 still has dead zero stores:\n{opt_p.stdout}", file=sys.stderr)
                        return 2
            if name in LIVE_TV_BR_COUNTS:
                exp_before, exp_after = LIVE_TV_BR_COUNTS[name]
                got_before = len(re.findall(r"\bbr\s+%", kir_src))
                got_after = len(re.findall(r"\bbr\s+%", opt_p.stdout))
                if got_before != exp_before or got_after != exp_after:
                    print(
                        f"FAIL pass-specific branch count {name}: expected br % {exp_before}->{exp_after}, "
                        f"got {got_before}->{got_after} in:\n{opt_p.stdout}",
                        file=sys.stderr,
                    )
                    return 2
            eq_p = subprocess.run(
                [kova, "verify-equiv", b_path, a_path, "--fn", fn_name, "--out", smt_path],
                capture_output=True,
                text=True,
            )
            if eq_p.returncode != 0:
                print(f"FAIL verify-equiv {name}:\n{eq_p.stderr or eq_p.stdout}", file=sys.stderr)
                return 2
            run_z3(z3, smt_path, expect_sat=False)
            print(f"  [Alive2 TV] {name:<40} -> PROVED 2^64 (unsat)")
            total += 1

        # Part 2b: Direct pair Alive2 TV (narrow load/store fusion + OP_BITCAST negative control!)
        for name, fn_name, expect_sat, b_src, a_src in PAIR_TV_CASES:
            b_path = os.path.join(tmp, f"{name}_before.kir")
            a_path = os.path.join(tmp, f"{name}_after.kir")
            smt_path = os.path.join(tmp, f"{name}.smt2")
            with open(b_path, "w", encoding="utf-8") as f:
                f.write(b_src)
            with open(a_path, "w", encoding="utf-8") as f:
                f.write(a_src)
            eq_p = subprocess.run(
                [kova, "verify-equiv", b_path, a_path, "--fn", fn_name, "--out", smt_path],
                capture_output=True,
                text=True,
            )
            if eq_p.returncode != 0:
                print(f"FAIL verify-equiv {name}:\n{eq_p.stderr or eq_p.stdout}", file=sys.stderr)
                return 2
            run_z3(z3, smt_path, expect_sat=expect_sat)
            tag = "NEG-CTRL REFUTED (sat)" if expect_sat else "PROVED 2^64 (unsat)"
            print(f"  [Alive2 TV] {name:<40} -> {tag}")
            total += 1

        # Part 3: Live Alive2 Negative Control (corrupted caller heap store MUST return `sat`!)
        bad_b = os.path.join(tmp, "tv_neg_before.kir")
        bad_a = os.path.join(tmp, "tv_neg_after.kir")
        bad_smt = os.path.join(tmp, "tv_neg_heap.smt2")
        with open(bad_b, "w", encoding="utf-8") as f:
            f.write(
                """module "tv_neg"
fn @write_ptr(ptr<as0>, i64) -> (i64) cc(c) {
entry(ptr<as0> %p, i64 %v):
    store %p, %v
    ret %v
}
"""
            )
        with open(bad_a, "w", encoding="utf-8") as f:
            f.write(
                """module "tv_neg"
fn @write_ptr(ptr<as0>, i64) -> (i64) cc(c) {
entry(ptr<as0> %p, i64 %v):
    ret %v
}
"""
            )
        eq_bad = subprocess.run(
            [kova, "verify-equiv", bad_b, bad_a, "--fn", "write_ptr", "--out", bad_smt],
            capture_output=True,
            text=True,
        )
        if eq_bad.returncode != 0:
            print(f"FAIL verify-equiv neg ctrl:\n{eq_bad.stderr or eq_bad.stdout}", file=sys.stderr)
            return 2
        run_z3(z3, bad_smt, expect_sat=True)
        print(f"  [Alive2 TV] {'tv_05_neg_ctrl_dropped_heap_store':<40} -> NEG-CTRL REFUTED (sat)")
        total += 1

        # Part 4: Wave 15A (K8) Exhaustive 2^64 QF_BV Equivalence Proofs for Narrow i8/i16 Bitops
        # Proves Kova's AArch64/x86_64 bitrev/clz/ctz/popcnt/rotl/rotr sequences match exact i8/i16
        # semantics across ALL 2^64 64-bit register inputs (including arbitrary dirty upper bits!).
        def emit_k8_smt(bw: int, kind: str, negative_ctrl: bool = False) -> str:
            mask = (1 << bw) - 1
            hi_bit = bw - 1
            # Exact reference spec over x_lo = x[bw-1:0]
            lines = ["(set-logic QF_BV)", "(declare-const x (_ BitVec 64))", "(declare-const s (_ BitVec 64))"]
            lines.append(f"(define-fun x32 () (_ BitVec 32) ((_ extract 31 0) x))")
            lines.append(f"(define-fun xlo () (_ BitVec {bw}) ((_ extract {hi_bit} 0) x))")
            lines.append(f"(define-fun xmask32 () (_ BitVec 32) ((_ zero_extend {32 - bw}) xlo))")
            lines.append(f"(define-fun xmask64 () (_ BitVec 64) ((_ zero_extend {64 - bw}) xlo))")
            # Helper: 32-bit rbit
            rbit32_bits = " ".join(f"((_ extract {i} {i}) v)" for i in range(32))
            lines.append(f"(define-fun rbit32 ((v (_ BitVec 32))) (_ BitVec 32) (concat {rbit32_bits}))")
            # Helper: 32-bit clz (exact cascading ite)
            clz32_expr = "(_ bv32 32)"
            for i in range(32):
                clz32_expr = f"(ite (= ((_ extract {i} {i}) v) #b1) (_ bv{31 - i} 32) {clz32_expr})"
            lines.append(f"(define-fun clz32 ((v (_ BitVec 32))) (_ BitVec 32) {clz32_expr})")
            # Helper: bw-bit exact clz / ctz / bitrev / popcnt
            clz_bw = f"(_ bv{bw} 32)"
            for i in range(bw):
                clz_bw = f"(ite (= ((_ extract {i} {i}) v) #b1) (_ bv{bw - 1 - i} 32) {clz_bw})"
            lines.append(f"(define-fun clz_bw ((v (_ BitVec {bw}))) (_ BitVec 32) {clz_bw})")
            ctz_bw = f"(_ bv{bw} 32)"
            for i in range(bw - 1, -1, -1):
                ctz_bw = f"(ite (= ((_ extract {i} {i}) v) #b1) (_ bv{i} 32) {ctz_bw})"
            lines.append(f"(define-fun ctz_bw ((v (_ BitVec {bw}))) (_ BitVec 32) {ctz_bw})")
            rbit_bw_bits = " ".join(f"((_ extract {i} {i}) v)" for i in range(bw))
            lines.append(
                f"(define-fun bitrev_bw ((v (_ BitVec {bw}))) (_ BitVec 32) "
                f"((_ zero_extend {32 - bw}) (concat {rbit_bw_bits})))"
            )
            pop_terms = " ".join(f"((_ zero_extend 31) ((_ extract {i} {i}) v))" for i in range(bw))
            lines.append(f"(define-fun popcnt_bw ((v (_ BitVec {bw}))) (_ BitVec 32) (bvadd {pop_terms}))")
            pop32_terms = " ".join(f"((_ zero_extend 31) ((_ extract {i} {i}) v))" for i in range(32))
            lines.append(f"(define-fun popcnt32 ((v (_ BitVec 32))) (_ BitVec 32) (bvadd {pop32_terms}))")

            if kind == "bitrev":
                spec = "(bitrev_bw xlo)"
                impl = f"(bvlshr (rbit32 x32) (_ bv{32 - bw} 32))"
                lines.append(f"(assert (distinct {impl} {spec}))")
            elif kind == "clz":
                spec = "(clz_bw xlo)"
                if negative_ctrl:
                    impl = "(clz32 x32)"
                else:
                    sent = 1 << (31 - bw)
                    impl = f"(clz32 (bvor (bvshl xmask32 (_ bv{32 - bw} 32)) (_ bv{sent} 32)))"
                lines.append(f"(assert (distinct {impl} {spec}))")
            elif kind == "ctz":
                spec = "(ctz_bw xlo)"
                sent = 1 << bw
                impl = f"(clz32 (rbit32 (bvor xmask32 (_ bv{sent} 32))))"
                lines.append(f"(assert (distinct {impl} {spec}))")
            elif kind == "popcnt":
                spec = "(popcnt_bw xlo)"
                impl = "(popcnt32 xmask32)"
                lines.append(f"(assert (distinct {impl} {spec}))")
            elif kind == "rotr":
                lines.append(f"(define-fun s_mod () (_ BitVec {bw}) (bvand ((_ extract {hi_bit} 0) s) (_ bv{bw - 1} {bw})))")
                lines.append(f"(define-fun s_inv () (_ BitVec {bw}) (bvand (bvneg s_mod) (_ bv{bw - 1} {bw})))")
                spec = "((_ zero_extend " + str(64 - bw) + ") (bvor (bvlshr xlo s_mod) (bvshl xlo s_inv)))"
                lines.append(f"(define-fun doubled () (_ BitVec 64) (bvor xmask64 (bvshl xmask64 (_ bv{bw} 64))))")
                lines.append(f"(define-fun sm64 () (_ BitVec 64) (bvand s (_ bv{bw - 1} 64)))")
                impl = f"(bvand (bvlshr doubled sm64) (_ bv{mask} 64))"
                lines.append(f"(assert (distinct {impl} {spec}))")
            elif kind == "rotl":
                lines.append(f"(define-fun s_mod () (_ BitVec {bw}) (bvand ((_ extract {hi_bit} 0) s) (_ bv{bw - 1} {bw})))")
                lines.append(f"(define-fun s_inv () (_ BitVec {bw}) (bvand (bvneg s_mod) (_ bv{bw - 1} {bw})))")
                spec = "((_ zero_extend " + str(64 - bw) + ") (bvor (bvshl xlo s_mod) (bvlshr xlo s_inv)))"
                lines.append(f"(define-fun doubled () (_ BitVec 64) (bvor xmask64 (bvshl xmask64 (_ bv{bw} 64))))")
                lines.append(f"(define-fun sm64 () (_ BitVec 64) (bvand s (_ bv{bw - 1} 64)))")
                impl = f"(bvand (bvlshr (bvshl doubled sm64) (_ bv{bw} 64)) (_ bv{mask} 64))"
                lines.append(f"(assert (distinct {impl} {spec}))")
            lines.append("(check-sat)")
            return "\n".join(lines) + "\n"

        k8_specs = [
            (8, "bitrev", False),
            (16, "bitrev", False),
            (8, "clz", False),
            (16, "clz", False),
            (8, "ctz", False),
            (16, "ctz", False),
            (8, "popcnt", False),
            (16, "popcnt", False),
            (8, "rotl", False),
            (16, "rotl", False),
            (8, "rotr", False),
            (16, "rotr", False),
            (8, "clz", True),
        ]
        for bw, kind, is_neg in k8_specs:
            k8_name = f"w15a_k8_i{bw}_{kind}" + ("_neg_ctrl" if is_neg else "")
            k8_path = os.path.join(tmp, f"{k8_name}.smt2")
            with open(k8_path, "w", encoding="utf-8") as f:
                f.write(emit_k8_smt(bw, kind, is_neg))
            run_z3(z3, k8_path, expect_sat=is_neg)
            tag = "NEG-CTRL REFUTED (sat)" if is_neg else "PROVED 2^64 (unsat)"
            print(f"  [Z3 K8 BV ] {k8_name:<40} -> {tag}")
            total += 1

        # Part 5: Wave 15B (P3 + K12) Exhaustive 2^64 QF_BV Multi-Cluster BST vs Linear OP_SWITCH Proof
        # Proves that partitioning `{0..3, 5, 1000..1003, 0xFC00..0xFC03}` into 3 dense jtable clusters +
        # 1 scalar cluster with balanced signed BST dispatch returns the EXACT same target as linear
        # OP_SWITCH for ALL 2^64 signed 64-bit scrutinee values (incl. holes, negative, INT64_MIN/MAX)!
        def emit_w15b_switch_bst_smt(negative_ctrl: bool = False) -> str:
            cases = [
                (-5, 7),
                (0, 10), (1, 11), (2, 12), (3, 13),
                (5, 15),
                (1000, 20), (1001, 21), (1002, 22), (1003, 23),
                (0xFC00, 30), (0xFC01, 31), (0xFC02, 32), (0xFC03, 33),
            ]
            def bv64(v: int) -> str:
                return f"(_ bv{v & 0xFFFFFFFFFFFFFFFF} 64)"
            # Linear reference spec
            lin = "(_ bv99 32)"
            for k, t in reversed(cases):
                lin = f"(ite (= x {bv64(k)}) (_ bv{t} 32) {lin})"
            # Cluster -1: scalar -5; Cluster 0: jtable [0..3]; Cluster 1: scalar 5;
            # Cluster 2: jtable [1000..1003]; Cluster 3: jtable [0xFC00..0xFC03]
            cm1 = f"(ite (= x {bv64(-5)}) (_ bv7 32) (_ bv99 32))"
            c0 = (
                "(ite (bvult (bvsub x (_ bv0 64)) (_ bv4 64)) "
                "(ite (= x (_ bv0 64)) (_ bv10 32) "
                "(ite (= x (_ bv1 64)) (_ bv11 32) "
                "(ite (= x (_ bv2 64)) (_ bv12 32) (_ bv13 32)))) (_ bv99 32))"
            )
            c1 = "(ite (= x (_ bv5 64)) (_ bv15 32) (_ bv99 32))"
            c2_idx = "(bvsub x (_ bv1000 64))"
            c2 = (
                f"(ite (= {c2_idx} (_ bv0 64)) (_ bv20 32) "
                f"(ite (= {c2_idx} (_ bv1 64)) (_ bv21 32) "
                f"(ite (= {c2_idx} (_ bv2 64)) (_ bv22 32) (_ bv23 32))))"
            )
            c3 = (
                "(ite (bvult (bvsub x (_ bv64512 64)) (_ bv4 64)) "
                "(ite (= x (_ bv64512 64)) (_ bv30 32) "
                "(ite (= x (_ bv64513 64)) (_ bv31 32) "
                "(ite (= x (_ bv64514 64)) (_ bv32 32) (_ bv33 32)))) (_ bv99 32))"
            )
            # Negative control uses UNSIGNED bvult/bvugt instead of signed bvslt/bvsgt -> fails on x = -5!
            lt_op = "bvult" if negative_ctrl else "bvslt"
            gt_op = "bvugt" if negative_ctrl else "bvsgt"
            c0_sub = f"(ite ({lt_op} x (_ bv0 64)) {cm1} {c0})"
            left_tree = f"(ite (= x (_ bv5 64)) (_ bv15 32) (ite ({lt_op} x (_ bv5 64)) {c0_sub} (_ bv99 32)))"
            bst = (
                f"(ite ({lt_op} x (_ bv1000 64)) {left_tree} "
                f"(ite ({gt_op} x (_ bv1003 64)) {c3} {c2}))"
            )
            return (
                "(set-logic QF_BV)\n"
                "(declare-const x (_ BitVec 64))\n"
                f"(assert (distinct {bst} {lin}))\n"
                "(check-sat)\n"
            )

        for neg in (False, True):
            sw_name = "w15b_p3_multicluster_bst" + ("_neg_ctrl" if neg else "")
            sw_path = os.path.join(tmp, f"{sw_name}.smt2")
            with open(sw_path, "w", encoding="utf-8") as f:
                f.write(emit_w15b_switch_bst_smt(neg))
            run_z3(z3, sw_path, expect_sat=neg)
            tag = "NEG-CTRL REFUTED (sat)" if neg else "PROVED 2^64 (unsat)"
            print(f"  [Z3 P3 BST] {sw_name:<40} -> {tag}")
            total += 1

        # Part 6: Wave 15C Post-RA Single-Def Immutable Value Equivalence (M_SYM_ADDR / M_SLOT_ADDR / M_MOV_IMM)
        # Proves that if two single-def vregs `u` and `v` share the same immutable symbol/slot/immediate ID,
        # substituting `u` for `v` in `sym_matches_vreg` preserves exact 64-bit value equality across all 2^64
        # runtime addresses (unsat), while distinct IDs are refuted (sat negative control)!
        for neg in (False, True):
            eq_name = "w15c_post_ra_single_def_equiv" + ("_neg_ctrl" if neg else "")
            eq_path = os.path.join(tmp, f"{eq_name}.smt2")
            sym_b_expr = "sym_id_other" if neg else "sym_id_a"
            smt_txt = (
                "(set-logic QF_UFBV)\n"
                "(declare-fun addr_of ((_ BitVec 32)) (_ BitVec 64))\n"
                "(declare-const sym_id_a (_ BitVec 32))\n"
                "(declare-const sym_id_other (_ BitVec 32))\n"
                "(declare-const v_u (_ BitVec 64))\n"
                "(declare-const v_v (_ BitVec 64))\n"
                "(assert (distinct sym_id_a sym_id_other))\n"
                "(assert (= v_u (addr_of sym_id_a)))\n"
                f"(assert (= v_v (addr_of {sym_b_expr})))\n"
                "(assert (distinct v_u v_v))\n"
                "(check-sat)\n"
            )
            with open(eq_path, "w", encoding="utf-8") as f:
                f.write(smt_txt)
            run_z3(z3, eq_path, expect_sat=neg)
            tag = "NEG-CTRL REFUTED (sat)" if neg else "PROVED 2^64 (unsat)"
            print(f"  [Z3 W15C  ] {eq_name:<40} -> {tag}")
            total += 1

        # Part 6.5: Phase IR-1A (`S-1`): Automatic Per-Pass Translation Validation (`--verify-opt`)
        # Runs `kova opt --verify-opt --verify-opt-out` across all 4 real passes (`mem2reg`,
        # `mem_opt`, `cfg_switch_dom`, `aegraph`), replays EVERY emitted `.smt2` obligation in Z3
        # (`unsat`), verifies `kova compile --verify-opt` binds exact SHA-256 of the emitted `.o`,
        # and verifies `--verify-opt-inject-bad-fold` fails closed with non-zero exit!
        ir1a_kir = os.path.join(tmp, "ir1a_auto_tv.kir")
        ir1a_opt = os.path.join(tmp, "ir1a_auto_tv.opt.kir")
        ir1a_obj = os.path.join(tmp, "ir1a_auto_tv.o")
        ir1a_opt_dir = os.path.join(tmp, "ir1a_tv_opt")
        ir1a_cmp_dir = os.path.join(tmp, "ir1a_tv_cmp")
        with open(ir1a_kir, "w", encoding="utf-8") as f:
            f.write(
                """module "ir1a_auto_tv"
fn @auto_tv_m2r_ae(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b):
    %s = stack_slot.noescape.ptr<as0> 8, align 8
    %z = const.i64 0
    %a0 = add.wrap.i64 %a, %z
    store %s, %a0, align 8
    %v = load.i64 %s, align 8
    %k1 = const.i64 3
    %k2 = const.i64 4
    %k7 = add.wrap.i64 %k1, %k2
    %sum = add.wrap.i64 %v, %k7
    %out = add.wrap.i64 %sum, %b
    ret %out
}
fn @auto_tv_mem_fwd(ptr<as0>, i64) -> (i64) cc(c) {
entry(ptr<as0> %p, i64 %x):
    store %p, %x, align 8
    %ld = load.i64 %p, align 8
    %r = add.wrap.i64 %ld, %x
    ret %r
}
fn @auto_tv_switch_dom(i8) -> (i64) cc(c) {
entry(i8 %tag):
    switch %tag, def(), [-1 => neg1(), 7 => c7()]
neg1():
    %c255 = const.i8 255
    %eq = icmp.eq.i1 %tag, %c255
    br %eq, ok_n1(), bad_n1()
ok_n1():
    %r1 = const.i64 42
    ret %r1
bad_n1():
    %r2 = const.i64 99
    ret %r2
c7():
    %r3 = const.i64 77
    ret %r3
def():
    %r4 = const.i64 0
    ret %r4
}
"""
            )
        tv_opt_proc = subprocess.run(
            [kova, "opt", ir1a_kir, ir1a_opt, "-O2", "--verify-opt", "--verify-opt-out", ir1a_opt_dir],
            capture_output=True,
            text=True,
        )
        if tv_opt_proc.returncode != 0:
            print(f"FAIL IR-1A opt --verify-opt:\n{tv_opt_proc.stderr or tv_opt_proc.stdout}", file=sys.stderr)
            return 2
        receipt_path = os.path.join(ir1a_opt_dir, "tv_receipt.json")
        if not os.path.isfile(receipt_path):
            print("FAIL IR-1A: tv_receipt.json was not written", file=sys.stderr)
            return 2
        receipt = json.load(open(receipt_path, "r", encoding="utf-8"))
        seen_passes = {rec["pass"] for rec in receipt.get("records", [])}
        required_passes = {"sroa", "mem2reg", "mem_opt", "slot_dse", "cfg_switch_dom", "aegraph"}
        # Also test K-3 SROA wide const-zero split + Per-Chunk Cross-Block DSE under `--verify-opt`!
        k3_kir = os.path.join(tmp, "k3_tv.kir")
        k3_opt = os.path.join(tmp, "k3_tv_opt.kir")
        k3_dir = os.path.join(tmp, "k3_tv_out")
        with open(k3_kir, "w", encoding="utf-8") as f:
            f.write(
                """module "k3_tv"
fn @k3_sroa_dse(i32, i8, i16) -> (i64) cc(c) {
entry(i32 %a, i8 %b, i16 %c):
    %s = stack_slot.ptr<as0> 16, align 8
    %z = const.i64 0
    store %s, %z, align 8
    %o8 = const.i64 8
    %p8 = ptr_add.ptr<as0> %s, %o8
    store %p8, %z, align 8
    store %s, %a, align 4
    %o4 = const.i64 4
    %p4 = ptr_add.ptr<as0> %s, %o4
    store %p4, %b, align 1
    %o6 = const.i64 6
    %p6 = ptr_add.ptr<as0> %s, %o6
    store %p6, %c, align 2
    %v0 = load.i32 %s, align 4
    %v1 = load.i8 %p4, align 1
    %v2 = load.i16 %p6, align 2
    %e0 = zext.i64 %v0
    %e1 = zext.i64 %v1
    %e2 = zext.i64 %v2
    %r1 = add.wrap.i64 %e0, %e1
    %r2 = add.wrap.i64 %r1, %e2
    ret %r2
}
fn @k3_chunk_dse_branch(i32, i64, i64) -> (i64) cc(c) {
entry(i32 %cond, i64 %x, i64 %y):
    %s = stack_slot.ptr<as0> 16, align 8
    %z = const.i64 0
    store %s, %z, align 8
    %o8 = const.i64 8
    %p8 = ptr_add.ptr<as0> %s, %o8
    store %p8, %y, align 8
    %c0 = const.i32 0
    %k = icmp.ne.i1 %cond, %c0
    br %k, bb1(), bb2()
bb1():
    store %s, %x, align 8
    jmp bb3()
bb2():
    %x1 = add.wrap.i64 %x, %o8
    store %s, %x1, align 8
    jmp bb3()
bb3():
    %o4 = const.i64 4
    %p4 = ptr_add.ptr<as0> %s, %o4
    %a = load.i64 %s, align 8
    %b = load.i64 %p8, align 8
    %c = load.i32 %p4, align 4
    %ec = zext.i64 %c
    %r0 = add.wrap.i64 %a, %b
    %r = add.wrap.i64 %r0, %ec
    ret %r
}
"""
            )
        k3_proc = subprocess.run(
            [kova, "opt", k3_kir, k3_opt, "-O2", "--verify-opt", "--verify-opt-out", k3_dir],
            capture_output=True,
            text=True,
        )
        if k3_proc.returncode != 0:
            print(f"FAIL K-3 opt --verify-opt:\n{k3_proc.stderr or k3_proc.stdout}", file=sys.stderr)
            return 2
        k3_rcpt = json.load(open(os.path.join(k3_dir, "tv_receipt.json"), "r", encoding="utf-8"))
        k3_seen = {rec["pass"] for rec in k3_rcpt.get("records", [])}
        if not {"sroa", "slot_dse"}.issubset(k3_seen):
            print(f"FAIL K-3: expected sroa & slot_dse in {sorted(k3_seen)}", file=sys.stderr)
            return 2
        for rec in k3_rcpt.get("records", []):
            sf = rec.get("smt_file", "")
            if sf:
                sp = os.path.join(k3_dir, sf)
                run_z3(z3, sp, expect_sat=False)
                print(f"  [Auto-TV  ] {rec['pass'] + ':' + rec['fn']:<40} -> PROVED 2^64 (unsat)")
                total += 1
        # Phase B3: Live Auto-TV for OP_SWITCH trampoline forwarding, escaping-param diamond
        # jump threading (Tier 1 + Tier 2), and cold-branch OP_STORE / INTRIN_MEMSET(65) sinking!
        b3_kir = os.path.join(tmp, "b3_tv.kir")
        b3_opt = os.path.join(tmp, "b3_tv_opt.kir")
        b3_dir = os.path.join(tmp, "b3_tv_out")
        with open(b3_kir, "w", encoding="utf-8") as f:
            f.write(
                """module "phase_b3_tv"
fn @b3_switch_tramp(i64, i64) -> (i64) cc(c) {
entry(i64 %k, i64 %x):
    switch %k, tdef(), [0 => t0(), 1 => t1(), 2 => t2()]
t0():
    jmp b_even()
t1():
    jmp b_odd()
t2():
    jmp t0()
tdef():
    jmp b_odd()
b_even():
    %c10 = const.i64 10
    %r0 = add.wrap.i64 %x, %c10
    ret %r0
b_odd():
    %c20 = const.i64 20
    %r1 = add.wrap.i64 %x, %c20
    ret %r1
}
fn @b3_escape_diamond(i64, i64, i64) -> (i64) cc(c) {
entry(i64 %tag, i64 %a, i64 %b):
    %c1 = const.i64 1
    %c2 = const.i64 2
    %e1 = icmp.eq.i1 %tag, %c1
    br %e1, p1(), chk2()
chk2():
    %e2 = icmp.eq.i1 %tag, %c2
    br %e2, p2(), p3()
p1():
    %ok1 = const.i8 1
    jmp merge(%a, %ok1)
p2():
    %ok2 = const.i8 1
    jmp merge(%b, %ok2)
p3():
    %z64 = const.i64 0
    %ok0 = const.i8 0
    jmp merge(%z64, %ok0)
merge(i64 %val, i8 %ok):
    %z8 = const.i8 0
    %cond = icmp.ne.i1 %ok, %z8
    br %cond, use_val(), err_arm()
use_val():
    %c7 = const.i64 7
    %r = add.wrap.i64 %val, %c7
    ret %r
err_arm():
    %neg1 = const.i64 -1
    ret %neg1
}
fn @b3_cold_memset65(i64, i8) -> (i64) cc(c) {
entry(i64 %n, i8 %b):
    %buf = stack_slot.ptr<as0> 65, align 1
    %z8 = const.i8 0
    %l65 = const.i64 65
    intrin.memset %buf, %z8, %l65
    %c100 = const.i64 100
    %fast = icmp.slt.i1 %n, %c100
    br %fast, ret_fast(), cold_fmt()
ret_fast():
    ret %n
cold_fmt():
    %o64 = const.i64 64
    %p64 = ptr_add.ptr<as0> %buf, %o64
    store %p64, %b, align 1
    %v0 = load.i8 %buf, align 1
    %v64 = load.i8 %p64, align 1
    %e0 = zext.i64 %v0
    %e64 = zext.i64 %v64
    %sum = add.wrap.i64 %e0, %e64
    ret %sum
}
fn @b3_schoolbook_umulh(i64) -> (i64) cc(c) {
entry(i64 %x):
    %m32 = const.i64 4294967295
    %c32 = const.i64 32
    %x0 = and.i64 %x, %m32
    %x1 = lshr.i64 %x, %c32
    %y0 = const.i64 6
    %y1 = const.i64 6
    %w0 = mul.wrap.i64 %x0, %y0
    %w0h = lshr.i64 %w0, %c32
    %p1 = mul.wrap.i64 %x1, %y0
    %t = add.wrap.i64 %p1, %w0h
    %t0 = and.i64 %t, %m32
    %t1 = lshr.i64 %t, %c32
    %p2 = mul.wrap.i64 %x0, %y1
    %w1 = add.wrap.i64 %t0, %p2
    %w1h = lshr.i64 %w1, %c32
    %p3 = mul.wrap.i64 %x1, %y1
    %hi0 = add.wrap.i64 %p3, %t1
    %hi = add.wrap.i64 %hi0, %w1h
    ret %hi
}
"""
            )
        b3_proc = subprocess.run(
            [kova, "opt", b3_kir, b3_opt, "-O2", "--verify-opt", "--verify-opt-out", b3_dir],
            capture_output=True,
            text=True,
        )
        if b3_proc.returncode != 0:
            print(f"FAIL Phase B3 opt --verify-opt:\n{b3_proc.stderr or b3_proc.stdout}", file=sys.stderr)
            return 2
        b3_rcpt = json.load(open(os.path.join(b3_dir, "tv_receipt.json"), "r", encoding="utf-8"))
        b3_seen = {(rec["pass"], rec["fn"]) for rec in b3_rcpt.get("records", [])}
        for want_pair in [
            ("cfg_switch_dom", "b3_switch_tramp"),
            ("cfg_switch_dom", "b3_escape_diamond"),
            ("slot_sink", "b3_cold_memset65"),
            ("aegraph", "b3_schoolbook_umulh"),
        ]:
            if want_pair not in b3_seen:
                print(f"FAIL Phase B3: expected {want_pair} in {sorted(b3_seen)}", file=sys.stderr)
                return 2
        for rec in b3_rcpt.get("records", []):
            sf = rec.get("smt_file", "")
            if sf:
                sp = os.path.join(b3_dir, sf)
                run_z3(z3, sp, expect_sat=False)
                print(f"  [Auto-TV  ] {rec['pass'] + ':' + rec['fn']:<40} -> PROVED 2^64 (unsat)")
                total += 1
        required_passes = {"mem2reg", "mem_opt", "cfg_switch_dom", "aegraph"}
        if not required_passes.issubset(seen_passes):
            print(f"FAIL IR-1A: expected passes {sorted(required_passes)}, got {sorted(seen_passes)}", file=sys.stderr)
            return 2
        if receipt.get("smt_checked_count", 0) < 4:
            print(f"FAIL IR-1A: expected >= 4 SMT-checked records, got {receipt.get('smt_checked_count')}", file=sys.stderr)
            return 2
        smt_replayed = 0
        for rec in receipt.get("records", []):
            sf = rec.get("smt_file", "")
            if sf:
                sp = os.path.join(ir1a_opt_dir, sf)
                if not os.path.isfile(sp):
                    print(f"FAIL IR-1A: missing SMT2 file {sp}", file=sys.stderr)
                    return 2
                smt_bytes = open(sp, "rb").read()
                if hashlib.sha256(smt_bytes).hexdigest() != rec.get("smt2_sha256", ""):
                    print(f"FAIL IR-1A: smt2_sha256 mismatch for {sf}", file=sys.stderr)
                    return 2
                run_z3(z3, sp, expect_sat=False)
                print(f"  [Auto-TV  ] {rec['pass'] + ':' + rec['fn']:<40} -> PROVED 2^64 (unsat)")
                smt_replayed += 1
                total += 1
        if smt_replayed < 4:
            print(f"FAIL IR-1A: replayed only {smt_replayed} SMT2 files", file=sys.stderr)
            return 2

        tv_cmp_proc = subprocess.run(
            [kova, "compile", ir1a_kir, "aarch64-macos", ir1a_obj, "-O2", "--verify-opt", "--verify-opt-out", ir1a_cmp_dir],
            capture_output=True,
            text=True,
        )
        if tv_cmp_proc.returncode != 0:
            print(f"FAIL IR-1A compile --verify-opt:\n{tv_cmp_proc.stderr or tv_cmp_proc.stdout}", file=sys.stderr)
            return 2
        cmp_receipt = json.load(open(os.path.join(ir1a_cmp_dir, "tv_receipt.json"), "r", encoding="utf-8"))
        obj_sha = hashlib.sha256(open(ir1a_obj, "rb").read()).hexdigest()
        if cmp_receipt.get("artifact_sha256") != obj_sha:
            print(f"FAIL IR-1A: artifact_sha256 mismatch ({cmp_receipt.get('artifact_sha256')} != {obj_sha})", file=sys.stderr)
            return 2
        print(f"  [Auto-TV  ] {'ir1a_compile_artifact_sha256_bound':<40} -> PASS (bound {obj_sha[:12]}...)")
        total += 1

        tv_neg_proc = subprocess.run(
            [kova, "opt", ir1a_kir, os.path.join(tmp, "ir1a_bad.kir"), "-O2", "--verify-opt", "--verify-opt-inject-bad-fold"],
            capture_output=True,
            text=True,
        )
        if tv_neg_proc.returncode == 0:
            print("FAIL IR-1A neg ctrl: --verify-opt-inject-bad-fold unexpectedly exited 0!", file=sys.stderr)
            return 2
        print(f"  [Auto-TV  ] {'ir1a_neg_ctrl_bad_fold_fail_closed':<40} -> NEG-CTRL REFUTED (exit {tv_neg_proc.returncode})")
        total += 1

        # Part 7: G1 64-bit QF_ABV/QF_BV Post-RA Emitter Peephole Equivalence (AArch64, x86_64, RV64)
        scripts_dir = os.path.dirname(os.path.abspath(__file__))
        if scripts_dir not in sys.path:
            sys.path.insert(0, scripts_dir)
        import verify_peepholes_z3

        total += verify_peepholes_z3.run_all_peephole_checks(z3)

        # Part 8: Live End-to-End Leaf Object-Code Machine-Code Refinement & 3-Way Negative Controls
        # (Mach-O ARM64, ELF64 AArch64, ELF64 x86_64: `kova compile --verify-mc-receipt` + `kova verify-obj`)
        p8_t0 = time.monotonic()
        leaf_kir = os.path.join(tmp, "leaf_mc_suite.kir")
        leaf_kir_src = """module "leaf_mc_suite"

fn @max_u8(i64, i64) -> (i64) cc(c) {
entry(i64 %x, i64 %y):
    %c = icmp.ult %x, %y
    %r = select.i64 %c, %y, %x
    ret %r
}

fn @clamp_i64(i64, i64, i64) -> (i64) cc(c) {
entry(i64 %x, i64 %lo, i64 %hi):
    %c1 = icmp.slt %x, %lo
    %t = select.i64 %c1, %lo, %x
    %c2 = icmp.sgt %t, %hi
    %r = select.i64 %c2, %hi, %t
    ret %r
}

fn @abs_i64(i64) -> (i64) cc(c) {
entry(i64 %x):
    %z = const.i64 0
    %neg = sub.wrap.i64 %z, %x
    %c = icmp.slt %x, %z
    %r = select.i64 %c, %neg, %x
    ret %r
}

fn @bounded_add(i64, i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b, i64 %lim):
    %s = add.wrap.i64 %a, %b
    %c = icmp.ugt %s, %lim
    %r = select.i64 %c, %lim, %s
    ret %r
}

fn @checked_div_nonzero(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b):
    %z = const.i64 0
    %is_zero = icmp.eq %b, %z
    br %is_zero, zero_ret(), do_div()
zero_ret():
    ret %z
do_div():
    %q = udiv.i64 %a, %b
    ret %q
}

fn @checked_sdiv_pos(i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b):
    %z = const.i64 0
    %bad = icmp.sle %b, %z
    br %bad, zero_ret(), do_sdiv()
zero_ret():
    ret %z
do_sdiv():
    %q = sdiv.i64 %a, %b
    ret %q
}

fn @bitwise_select(i64, i64, i64) -> (i64) cc(c) {
entry(i64 %mask, i64 %a, i64 %b):
    %d = xor.i64 %a, %b
    %m = and.i64 %d, %mask
    %r = xor.i64 %b, %m
    ret %r
}
"""
        with open(leaf_kir, "w", encoding="utf-8") as f:
            f.write(leaf_kir_src)
        leaf_bad_kir = os.path.join(tmp, "leaf_mc_bad.kir")
        with open(leaf_bad_kir, "w", encoding="utf-8") as f:
            f.write(
                """module "leaf_mc_bad"
fn @max_u8(i64, i64) -> (i64) cc(c) {
entry(i64 %x, i64 %y):
    ret %x
}
"""
            )
        leaf_kir_sha = hashlib.sha256(leaf_kir_src.encode("utf-8")).hexdigest()
        leaf_fns = [
            "max_u8",
            "clamp_i64",
            "abs_i64",
            "bounded_add",
            "checked_div_nonzero",
            "checked_sdiv_pos",
            "bitwise_select",
        ]
        for tgt, exp_arch, exp_fmt in [
            ("aarch64-macos", "aarch64", "macho"),
            ("aarch64-linux", "aarch64", "elf64"),
            ("x86_64-linux", "x86_64", "elf64"),
        ]:
            tgt_t0 = time.monotonic()
            obj_p = os.path.join(tmp, f"leaf_{tgt}.o")
            rcpt_cmp = os.path.join(tmp, f"leaf_{tgt}_compile_rcpt.json")
            cproc = subprocess.run(
                [
                    kova,
                    "compile",
                    leaf_kir,
                    tgt,
                    obj_p,
                    "-O3",
                    "--verify-mc-receipt",
                    rcpt_cmp,
                    "--verify-mc-fn",
                    "max_u8",
                ],
                capture_output=True,
                text=True,
                timeout=60,
            )
            if cproc.returncode != 0:
                print(f"FAIL Part 8 compile --verify-mc-receipt ({tgt}):\n{cproc.stderr or cproc.stdout}", file=sys.stderr)
                return 2
            rcpt_data = json.load(open(rcpt_cmp, "r", encoding="utf-8"))
            obj_bytes = open(obj_p, "rb").read()
            assert rcpt_data["schema"] == "kova-mc-receipt-v1"
            assert rcpt_data["endpoint"] == "machine_code"
            assert rcpt_data["verdict"] == "RefinedMachineCode"
            assert rcpt_data["arch"] == exp_arch and rcpt_data["format"] == exp_fmt
            assert rcpt_data["object_sha256"] == hashlib.sha256(obj_bytes).hexdigest()
            assert rcpt_data["kir_sha256"] == leaf_kir_sha
            co = rcpt_data["code_offset"]
            cs = rcpt_data["code_size"]
            assert rcpt_data["code_sha256"] == hashlib.sha256(obj_bytes[co : co + cs]).hexdigest()
            total += 1
            print(f"  [Leaf-MC  ] {tgt + ':compile--verify-mc-receipt':<40} -> PASS (machine_code, {cs}B)", flush=True)

            for fn_name in leaf_fns:
                fn_rcpt = os.path.join(tmp, f"leaf_{tgt}_{fn_name}.json")
                fn_smt = os.path.join(tmp, f"leaf_{tgt}_{fn_name}.smt2")
                vproc = subprocess.run(
                    [
                        kova,
                        "verify-obj",
                        obj_p,
                        "--fn",
                        fn_name,
                        "--kir",
                        leaf_kir,
                        "--receipt",
                        fn_rcpt,
                        "--emit-smt",
                        fn_smt,
                        "--json",
                    ],
                    capture_output=True,
                    text=True,
                    timeout=60,
                )
                if vproc.returncode != 0:
                    print(f"FAIL Part 8 verify-obj {tgt}:{fn_name}:\n{vproc.stderr or vproc.stdout}", file=sys.stderr)
                    return 2
                vj = json.loads(vproc.stdout)
                assert vj["verdict"] == "RefinedMachineCode" and vj["endpoint"] == "machine_code"
                if exp_arch == "x86_64" and fn_name in ("checked_div_nonzero", "checked_sdiv_pos"):
                    smt_txt = open(fn_smt, "r", encoding="utf-8").read()
                    assert "(define-fun mc_divq_" in smt_txt
                    assert "mc_divn_" not in smt_txt and "() (_ BitVec 128) (ite" not in smt_txt, (
                        f"FAIL Part 8 {tgt}:{fn_name}: unexpected 128-bit bvudiv/bvsdiv in SMT-LIB2!"
                    )
                    assert "(set-option :timeout 30000)" in smt_txt
                chk = subprocess.run(
                    [kova, "verify-obj", "--check-receipt", fn_rcpt, obj_p, "--kir", leaf_kir],
                    capture_output=True,
                    text=True,
                    timeout=60,
                )
                if chk.returncode != 0:
                    print(f"FAIL Part 8 --check-receipt {tgt}:{fn_name}:\n{chk.stderr or chk.stdout}", file=sys.stderr)
                    return 2
                total += 1
            print(
                f"  [Leaf-MC  ] {tgt + ':7_leaf_fns_verify+check-receipt':<40} -> PROVED 2^64 (7/7, {time.monotonic() - tgt_t0:.2f}s)",
                flush=True,
            )

            # Neg-1: Bad implementation body (`max_u8` returns `x` unconditionally) -> Refuted
            bad_obj = os.path.join(tmp, f"leaf_bad_{tgt}.o")
            subprocess.run([kova, "compile", leaf_bad_kir, tgt, bad_obj, "-O3"], check=True, capture_output=True, timeout=60)
            n1 = subprocess.run(
                [kova, "verify-obj", bad_obj, "--fn", "max_u8", "--kir", leaf_kir, "--json"],
                capture_output=True,
                text=True,
                timeout=60,
            )
            if n1.returncode == 0:
                print(f"FAIL Part 8 Neg-1 ({tgt}): bad body unexpectedly passed!", file=sys.stderr)
                return 2
            n1j = json.loads(n1.stdout)
            assert n1j["verdict"] == "Refuted" and n1j["endpoint"] == "unverified"
            total += 1

            # Neg-2: Tampered emitted machine-code bytes -> Refuted + receipt seal rejects tampered .o & forged JSON
            tamp_bytes = bytearray(obj_bytes)
            if exp_arch == "aarch64":
                w_off = co + 4
                w = int.from_bytes(tamp_bytes[w_off : w_off + 4], "little")
                swapped = w ^ ((1 << 16) | (1 << 5))
                tamp_bytes[w_off : w_off + 4] = swapped.to_bytes(4, "little")
            else:
                cmov_pos = -1
                for p in range(co, co + cs - 2):
                    if tamp_bytes[p] == 0x48 and tamp_bytes[p + 1] == 0x0F and 0x40 <= tamp_bytes[p + 2] <= 0x4F:
                        cmov_pos = p + 2
                        break
                assert cmov_pos >= 0, f"expected CMOV in x86_64 max_u8 span"
                tamp_bytes[cmov_pos] ^= 1
            tamp_obj = os.path.join(tmp, f"leaf_tamp_{tgt}.o")
            with open(tamp_obj, "wb") as f:
                f.write(tamp_bytes)
            tamp_rcpt_p = os.path.join(tmp, f"leaf_tamp_{tgt}.json")
            n2 = subprocess.run(
                [kova, "verify-obj", tamp_obj, "--fn", "max_u8", "--kir", leaf_kir, "--receipt", tamp_rcpt_p, "--json"],
                capture_output=True,
                text=True,
                timeout=60,
            )
            if n2.returncode == 0:
                print(f"FAIL Part 8 Neg-2 ({tgt}): tampered machine code unexpectedly passed!", file=sys.stderr)
                return 2
            n2j = json.loads(n2.stdout)
            assert n2j["verdict"] == "Refuted" and n2j["endpoint"] == "unverified"
            chk_tamp = subprocess.run(
                [kova, "verify-obj", "--check-receipt", rcpt_cmp, tamp_obj, "--kir", leaf_kir],
                capture_output=True,
                text=True,
                timeout=60,
            )
            if chk_tamp.returncode == 0:
                print(f"FAIL Part 8 Neg-2 ({tgt}): clean receipt accepted tampered object!", file=sys.stderr)
                return 2
            forged_json = open(tamp_rcpt_p, "r", encoding="utf-8").read()
            forged_json = forged_json.replace('"Refuted"', '"RefinedMachineCode"').replace('"unverified"', '"machine_code"')
            forged_p = os.path.join(tmp, f"leaf_forged_{tgt}.json")
            with open(forged_p, "w", encoding="utf-8") as f:
                f.write(forged_json)
            chk_forged = subprocess.run(
                [kova, "verify-obj", "--check-receipt", forged_p, tamp_obj],
                capture_output=True,
                text=True,
                timeout=60,
            )
            if chk_forged.returncode == 0:
                print(f"FAIL Part 8 Neg-2 ({tgt}): forged receipt unexpectedly passed seal check!", file=sys.stderr)
                return 2
            total += 1

            # Neg-3: Unsupported instruction injection (`BL #0` on A64, `CALL rel32` on x64) -> Unsupported
            unsup_bytes = bytearray(obj_bytes)
            if exp_arch == "aarch64":
                unsup_bytes[co + 4 : co + 8] = (0x94000000).to_bytes(4, "little")
            else:
                unsup_bytes[co : co + 5] = bytes([0xE8, 0x00, 0x00, 0x00, 0x00])
            unsup_obj = os.path.join(tmp, f"leaf_unsup_{tgt}.o")
            with open(unsup_obj, "wb") as f:
                f.write(unsup_bytes)
            n3 = subprocess.run(
                [kova, "verify-obj", unsup_obj, "--fn", "max_u8", "--kir", leaf_kir, "--json"],
                capture_output=True,
                text=True,
                timeout=60,
            )
            if n3.returncode == 0:
                print(f"FAIL Part 8 Neg-3 ({tgt}): unsupported opcode injection unexpectedly passed!", file=sys.stderr)
                return 2
            n3j = json.loads(n3.stdout)
            assert n3j["verdict"] == "Unsupported" and n3j["endpoint"] == "unverified"
            total += 1
            print(
                f"  [Leaf-MC  ] {tgt + ':3way_neg_controls+tamper_seal':<40} -> NEG-CTRL REFUTED/FAIL-CLOSED (3/3, {time.monotonic() - tgt_t0:.2f}s total)",
                flush=True,
            )
        print(f"  [Leaf-MC  ] {'part8_total_elapsed':<40} -> {time.monotonic() - p8_t0:.2f}s (0 128-bit div queries)", flush=True)

        # 9. Wave REV-1a Track D: Live Compiled RV32 ELF32 Object-Code Unsigned FP Refinement (QF_FPBV)
        import struct
        rv32_fp_kir = os.path.join(tmp, "rev1a_rv32_fp.kir")
        with open(rv32_fp_kir, "w", encoding="utf-8") as f:
            f.write(
                """module "rev1a_rv32_fp"
fn @u32_to_f32(i32) -> (f32) cc(c) {
entry(i32 %x):
    %r = uitofp.f32 %x
    ret %r
}
fn @f32_to_u32(f32) -> (i32) cc(c) {
entry(f32 %x):
    %r = fptoui.i32 %x
    ret %r
}
"""
            )
        rv32_obj = os.path.join(tmp, "rev1a_rv32_fp.o")
        subprocess.run([kova, "compile", rv32_fp_kir, "riscv32", rv32_obj], check=True, capture_output=True, timeout=60)
        elf32 = open(rv32_obj, "rb").read()
        assert elf32[:4] == b"\x7fELF" and elf32[4] == 1 and elf32[5] == 1
        e_shoff, = struct.unpack_from("<I", elf32, 32)
        e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", elf32, 46)
        sh_str_off, sh_str_sz = struct.unpack_from("<II", elf32, e_shoff + e_shstrndx * e_shentsize + 16)
        shstr = elf32[sh_str_off : sh_str_off + sh_str_sz]
        text_bytes = b""
        for si in range(e_shnum):
            sb = e_shoff + si * e_shentsize
            sh_name, sh_type, _, _, sh_off, sh_sz = struct.unpack_from("<6I", elf32, sb)
            end = shstr.find(b"\x00", sh_name)
            sname = shstr[sh_name:end].decode("ascii", errors="ignore")
            if sname == ".text":
                text_bytes = elf32[sh_off : sh_off + sh_sz]
                break
        assert len(text_bytes) >= 8 and len(text_bytes) % 4 == 0
        words = [struct.unpack_from("<I", text_bytes, off)[0] for off in range(0, len(text_bytes), 4)]
        u2f_words = [w for w in words if (w & 0x7F) == 0x53 and ((w >> 25) & 0x7F) == 0x68]
        f2u_words = [w for w in words if (w & 0x7F) == 0x53 and ((w >> 25) & 0x7F) == 0x60]
        assert len(u2f_words) == 1 and len(f2u_words) == 1, f"unexpected RV32 FP words: {u2f_words}, {f2u_words}"
        w_u2f = u2f_words[0]
        w_f2u = f2u_words[0]
        rv32_fp_hdr = """(set-logic QF_FPBV)
(define-fun dec_f7  ((w (_ BitVec 32))) (_ BitVec 7) ((_ extract 31 25) w))
(define-fun dec_rs2 ((w (_ BitVec 32))) (_ BitVec 5) ((_ extract 24 20) w))
(define-fun dec_f3  ((w (_ BitVec 32))) (_ BitVec 3) ((_ extract 14 12) w))
(define-fun dec_opc ((w (_ BitVec 32))) (_ BitVec 7) ((_ extract 6 0) w))
(define-fun rv32_fcvt_s_int ((w (_ BitVec 32)) (x (_ BitVec 32))) Float32
  (ite (and (= (dec_opc w) #b1010011) (= (dec_f7 w) #b1101000) (= (dec_f3 w) #b000) (= (dec_rs2 w) #b00001))
    ((_ to_fp_unsigned 8 24) RNE x)
    ((_ to_fp 8 24) RNE x)))
(define-fun rv32_fcvt_int_s ((w (_ BitVec 32)) (f Float32)) (_ BitVec 32)
  (ite (and (= (dec_opc w) #b1010011) (= (dec_f7 w) #b1100000) (= (dec_f3 w) #b001) (= (dec_rs2 w) #b00001))
    ((_ fp.to_ubv 32) RTZ f)
    ((_ fp.to_sbv 32) RTZ f)))
"""
        rv32_obj_checks = [
            (
                "rv32_obj_uitofp_fcvt_s_wu",
                rv32_fp_hdr
                + f"(declare-const x (_ BitVec 32))\n"
                + f"(assert (not (= (rv32_fcvt_s_int (_ bv{w_u2f} 32) x) ((_ to_fp_unsigned 8 24) RNE x))))\n(check-sat)\n",
                "unsat",
            ),
            (
                "rv32_obj_fptoui_fcvt_wu_s",
                rv32_fp_hdr
                + f"(declare-const f Float32)\n"
                + "(assert (fp.geq f ((_ to_fp 8 24) #x00000000)))\n"
                + "(assert (fp.lt  f ((_ to_fp 8 24) #x4f800000)))\n"
                + f"(assert (distinct (rv32_fcvt_int_s (_ bv{w_f2u} 32) f) ((_ fp.to_ubv 32) RTZ f)))\n(check-sat)\n",
                "unsat",
            ),
            (
                "rv32_obj_neg_flip_rs2_uitofp_0x80000000",
                rv32_fp_hdr
                + f"(define-fun w_mut () (_ BitVec 32) (_ bv{w_u2f ^ (1 << 20)} 32))\n"
                + "(assert (not (= (rv32_fcvt_s_int w_mut #x80000000) ((_ to_fp_unsigned 8 24) RNE #x80000000))))\n(check-sat)\n",
                "sat",
            ),
            (
                "rv32_obj_neg_flip_rs2_fptoui_2p31",
                rv32_fp_hdr
                + f"(define-fun w_mut () (_ BitVec 32) (_ bv{w_f2u ^ (1 << 20)} 32))\n"
                + "(define-fun f () Float32 ((_ to_fp 8 24) #x4f000000))\n"
                + "(assert (distinct (rv32_fcvt_int_s w_mut f) ((_ fp.to_ubv 32) RTZ f)))\n(check-sat)\n",
                "sat",
            ),
        ]
        for cname, qtxt, exp in rv32_obj_checks:
            qp = os.path.join(tmp, f"{cname}.smt2")
            with open(qp, "w", encoding="utf-8") as f:
                f.write(qtxt)
            got = run_z3(z3, qp, exp == "sat")
            if got != exp:
                print(f"FAIL Part 9 {cname}: expected `{exp}`, got `{got}`", file=sys.stderr)
                return 2
            total += 1
        print(
            f"  [RV32-FP  ] {'elf32_obj_uitofp+fptoui+2neg_ctrls':<40} -> PROVED 2^32 + NEG-CTRL REFUTED (4/4)",
            flush=True,
        )

        # 10. Wave REV-1a Tier-3 Meta-Verification: Narrow-Width TV Soundness Fuzzer (100% SAT on Mutants!)
        tv_fuzz_cases: list[tuple[str, str, str, str]] = []
        for wt in ("i8", "i16", "i32"):
            tv_fuzz_cases.extend(
                [
                    (
                        f"tvfuzz_sdiv_m1_drop_trap_{wt}",
                        f'module "b"\nfn @f({wt}) -> ({wt}) cc(c) {{\nentry({wt} %x):\n  %m1 = const.{wt} -1\n  %r = sdiv.{wt} %x, %m1\n  ret %r\n}}\n',
                        f'module "a"\nfn @f({wt}) -> ({wt}) cc(c) {{\nentry({wt} %x):\n  %r = neg.wrap.{wt} %x\n  ret %r\n}}\n',
                        "sat",
                    ),
                    (
                        f"tvfuzz_srem_m1_drop_trap_{wt}",
                        f'module "b"\nfn @f({wt}) -> ({wt}) cc(c) {{\nentry({wt} %x):\n  %m1 = const.{wt} -1\n  %r = srem.{wt} %x, %m1\n  ret %r\n}}\n',
                        f'module "a"\nfn @f({wt}) -> ({wt}) cc(c) {{\nentry({wt} %x):\n  %r = const.{wt} 0\n  ret %r\n}}\n',
                        "sat",
                    ),
                    (
                        f"tvfuzz_sdiv_to_udiv_{wt}",
                        f'module "b"\nfn @f({wt}, {wt}) -> ({wt}) cc(c) {{\nentry({wt} %x, {wt} %y):\n  %r = sdiv.{wt} %x, %y\n  ret %r\n}}\n',
                        f'module "a"\nfn @f({wt}, {wt}) -> ({wt}) cc(c) {{\nentry({wt} %x, {wt} %y):\n  %r = udiv.{wt} %x, %y\n  ret %r\n}}\n',
                        "sat",
                    ),
                    (
                        f"tvfuzz_srem_to_urem_{wt}",
                        f'module "b"\nfn @f({wt}, {wt}) -> ({wt}) cc(c) {{\nentry({wt} %x, {wt} %y):\n  %r = srem.{wt} %x, %y\n  ret %r\n}}\n',
                        f'module "a"\nfn @f({wt}, {wt}) -> ({wt}) cc(c) {{\nentry({wt} %x, {wt} %y):\n  %r = urem.{wt} %x, %y\n  ret %r\n}}\n',
                        "sat",
                    ),
                    (
                        f"tvfuzz_sdiv2_to_ashr1_{wt}",
                        f'module "b"\nfn @f({wt}) -> ({wt}) cc(c) {{\nentry({wt} %x):\n  %c2 = const.{wt} 2\n  %r = sdiv.{wt} %x, %c2\n  ret %r\n}}\n',
                        f'module "a"\nfn @f({wt}) -> ({wt}) cc(c) {{\nentry({wt} %x):\n  %c1 = const.{wt} 1\n  %r = ashr.{wt} %x, %c1\n  ret %r\n}}\n',
                        "sat",
                    ),
                    (
                        f"tvfuzz_add_ovf_to_wrap_{wt}",
                        f'module "b"\nfn @f({wt}, {wt}) -> ({wt}) cc(c) {{\nentry({wt} %x, {wt} %y):\n  %r = add.ovf.{wt} %x, %y\n  ret %r\n}}\n',
                        f'module "a"\nfn @f({wt}, {wt}) -> ({wt}) cc(c) {{\nentry({wt} %x, {wt} %y):\n  %r = add.wrap.{wt} %x, %y\n  ret %r\n}}\n',
                        "sat",
                    ),
                    (
                        f"tvfuzz_sub_ovf_to_wrap_{wt}",
                        f'module "b"\nfn @f({wt}, {wt}) -> ({wt}) cc(c) {{\nentry({wt} %x, {wt} %y):\n  %r = sub.ovf.{wt} %x, %y\n  ret %r\n}}\n',
                        f'module "a"\nfn @f({wt}, {wt}) -> ({wt}) cc(c) {{\nentry({wt} %x, {wt} %y):\n  %r = sub.wrap.{wt} %x, %y\n  ret %r\n}}\n',
                        "sat",
                    ),
                    (
                        f"tvfuzz_mul_ovf_to_wrap_{wt}",
                        f'module "b"\nfn @f({wt}, {wt}) -> ({wt}) cc(c) {{\nentry({wt} %x, {wt} %y):\n  %r = mul.ovf.{wt} %x, %y\n  ret %r\n}}\n',
                        f'module "a"\nfn @f({wt}, {wt}) -> ({wt}) cc(c) {{\nentry({wt} %x, {wt} %y):\n  %r = mul.wrap.{wt} %x, %y\n  ret %r\n}}\n',
                        "sat",
                    ),
                    (
                        f"tvfuzz_neg_ovf_to_wrap_{wt}",
                        f'module "b"\nfn @f({wt}) -> ({wt}) cc(c) {{\nentry({wt} %x):\n  %r = neg.ovf.{wt} %x\n  ret %r\n}}\n',
                        f'module "a"\nfn @f({wt}) -> ({wt}) cc(c) {{\nentry({wt} %x):\n  %r = neg.wrap.{wt} %x\n  ret %r\n}}\n',
                        "sat",
                    ),
                    (
                        f"tvfuzz_ok_udiv2_lshr1_{wt}",
                        f'module "b"\nfn @f({wt}) -> ({wt}) cc(c) {{\nentry({wt} %x):\n  %c2 = const.{wt} 2\n  %r = udiv.{wt} %x, %c2\n  ret %r\n}}\n',
                        f'module "a"\nfn @f({wt}) -> ({wt}) cc(c) {{\nentry({wt} %x):\n  %c1 = const.{wt} 1\n  %r = lshr.{wt} %x, %c1\n  ret %r\n}}\n',
                        "unsat",
                    ),
                ]
            )
        # Additional narrow-width `sext i8 -> i32` vs `zext i8 -> i32` mutant
        tv_fuzz_cases.append(
            (
                "tvfuzz_sext_i8_i32_to_zext",
                'module "b"\nfn @f(i8) -> (i32) cc(c) {\nentry(i8 %x):\n  %r = sext.i32 %x\n  ret %r\n}\n',
                'module "a"\nfn @f(i8) -> (i32) cc(c) {\nentry(i8 %x):\n  %r = zext.i32 %x\n  ret %r\n}\n',
                "sat",
            )
        )
        fuzz_mutants = 0
        fuzz_ok = 0
        for cname, b_src, a_src, exp in tv_fuzz_cases:
            bp = os.path.join(tmp, f"{cname}_b.kir")
            ap = os.path.join(tmp, f"{cname}_a.kir")
            sp = os.path.join(tmp, f"{cname}.smt2")
            with open(bp, "w", encoding="utf-8") as f:
                f.write(b_src)
            with open(ap, "w", encoding="utf-8") as f:
                f.write(a_src)
            eq_p = subprocess.run(
                [kova, "verify-equiv", bp, ap, "--fn", "f", "--out", sp],
                capture_output=True,
                text=True,
                timeout=30,
            )
            if eq_p.returncode != 0:
                print(f"FAIL Part 10 verify-equiv {cname}:\n{eq_p.stderr or eq_p.stdout}", file=sys.stderr)
                return 2
            got = run_z3(z3, sp, exp == "sat")
            if got != exp:
                print(
                    f"FAIL Part 10 TV Soundness Fuzzer `{cname}`: expected `{exp}`, got `{got}` (FALSE UNSAT/SAT!)",
                    file=sys.stderr,
                )
                return 2
            if exp == "sat":
                fuzz_mutants += 1
            else:
                fuzz_ok += 1
            total += 1
        print(
            f"  [TV-FUZZ  ] {'narrow_width_mutants+controls':<40} -> {fuzz_mutants}/{fuzz_mutants} MUTANTS REFUTED (sat), {fuzz_ok}/{fuzz_ok} CONTROLS PROVED (unsat)",
            flush=True,
        )

    print(f"Z3 64-BIT SMT + LIVE ALIVE2 TV + G1 PEEPHOLE + LEAF-MC + RV32-FP + TV-FUZZ PASS: {total}/{total} obligations verified!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
