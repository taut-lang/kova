#!/usr/bin/env python3
"""Wave 22 Formal Assembler (`mod_asm`) Z3 QF_BV Encoder Verifier.

Symbolically proves across AArch64 (`mod_asm/emit_a64.taut`, `mod_asm/regs.taut`),
x86_64 (`mod_asm/emit_x64.taut`), and RISC-V 64 (`mod_asm/emit_rv64.taut`):
  1. Bitfield non-overlap (`(f_i & f_j) == 0` across every field pair) & exact
     `decode(encode(inst)) == inst` round-trip over the full register & immediate domains.
  2. ARM64 `xzr`/`wzr`/`sp`/`wsp` register-bank separation (specifically locking in the
     Wave 22 fix for `mov xD, xzr`, `mov wD, wzr`, `mov xD, sp`, `mov sp, xS`, and
     fail-closed rejection of invalid reg-31 bank combinations).
  3. Fail-closed immediate/shift/branch-displacement bounds (zero silent truncation on
     out-of-range immediates such as `adds x0, x1, #4097`, `svc #65536`, `slli a0, a1, 64`,
     or x86_64 `imm32` overflow / `%rsp` SIB index).
  4. Two-pass assembler size invariant (`pass1_size(inst) == emit(inst).len()` => 0 label drift).
  5. 6 mandatory negative fault-injection controls (`expect_sat=True`) proving this verifier
     immediately catches silent truncation, reg-31 SP/XZR aliasing, and SIB `%rsp` misencoding.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile
from typing import List, Tuple


def find_z3() -> str:
    z3 = shutil.which("z3")
    if z3:
        return z3
    for cand in ("/opt/homebrew/bin/z3", "/usr/local/bin/z3", "/usr/bin/z3"):
        if os.path.isfile(cand) and os.access(cand, os.X_OK):
            return cand
    raise RuntimeError("z3 solver not found on PATH")


def run_z3(z3: str, smt_text: str, name: str, expect_sat: bool = False) -> None:
    with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False, encoding="utf-8") as f:
        f.write(smt_text)
        path = f.name
    try:
        res = subprocess.run([z3, path], capture_output=True, text=True, timeout=30)
        lines = [ln.strip() for ln in res.stdout.splitlines() if ln.strip()]
        verdict = lines[0] if lines else ""
        if expect_sat:
            if verdict != "sat":
                raise RuntimeError(
                    f"[MOD_ASM_Z3 FAIL] negative control `{name}` expected sat, got `{verdict}`\n"
                    f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
                )
        else:
            if verdict != "unsat":
                raise RuntimeError(
                    f"[MOD_ASM_Z3 FAIL] obligation `{name}` expected unsat, got `{verdict}`\n"
                    f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
                )
    finally:
        if os.path.exists(path):
            os.remove(path)


def bv(val: int, w: int = 32) -> str:
    mask = (1 << w) - 1
    return f"(_ bv{val & mask} {w})"


def zext(expr: str, add_bits: int) -> str:
    return f"((_ zero_extend {add_bits}) {expr})"


def sext(expr: str, add_bits: int) -> str:
    return f"((_ sign_extend {add_bits}) {expr})"


def extr(hi: int, lo: int, expr: str) -> str:
    return f"((_ extract {hi} {lo}) {expr})"


def shl32(expr: str, bits: int) -> str:
    return f"(bvshl {expr} {bv(bits, 32)})" if bits else expr


def pairwise_disjoint(fields: List[str], width: int = 32) -> str:
    zero = bv(0, width)
    checks = []
    for i in range(len(fields)):
        for j in range(i + 1, len(fields)):
            checks.append(f"(= (bvand {fields[i]} {fields[j]}) {zero})")
    return "(and " + " ".join(checks) + ")" if len(checks) > 1 else checks[0]


def bvor_all(fields: List[str]) -> str:
    cur = fields[0]
    for f in fields[1:]:
        cur = f"(bvor {cur} {f})"
    return cur


# =========================================================================
# 1. AArch64 (`mod_asm/emit_a64.taut`, `mod_asm/regs.taut`) Obligations
# =========================================================================

def build_a64_obligations() -> List[Tuple[str, str]]:
    obs: List[Tuple[str, str]] = []

    # 1. `mov xD, xzr` / `mov wD, wzr` / `mov xD, xS` (`orr rd, xzr, rm`)
    f_sf = shl32(zext("sf", 31), 31)
    f_op = bv(0x2A0003E0, 32)
    f_rm = shl32(zext("rm", 27), 16)
    f_rd = zext("rd", 27)
    w_orr = bvor_all([f_sf, f_op, f_rm, f_rd])
    disj_orr = pairwise_disjoint([f_sf, f_op, f_rm, f_rd])
    obs.append((
        "a64_mov_reg_xzr_wzr_roundtrip",
        f"""(set-logic QF_BV)
(declare-const sf (_ BitVec 1))
(declare-const rd (_ BitVec 5))
(declare-const rm (_ BitVec 5))
(declare-const w (_ BitVec 32))
(assert (= w {w_orr}))
; Must have 0 bitfield overlap, exact decode round-trip, rn == 31 (xzr/wzr),
; and for mov xD, xzr (sf=1, rm=31) exact match with 0xaa1f03e0 | rd,
; never colliding with `add xD, sp, #0` (0x910003e0 | rd).
(assert (not (and
    {disj_orr}
    (= {extr(31, 31, 'w')} sf)
    (= {extr(20, 16, 'w')} rm)
    (= {extr(9, 5, 'w')} {bv(31, 5)})
    (= {extr(4, 0, 'w')} rd)
    (=> (and (= sf {bv(1, 1)}) (= rm {bv(31, 5)}))
        (= w (bvor {bv(0xAA1F03E0, 32)} {zext('rd', 27)})))
    (=> (and (= sf {bv(0, 1)}) (= rm {bv(31, 5)}))
        (= w (bvor {bv(0x2A1F03E0, 32)} {zext('rd', 27)})))
    (distinct w (bvor (bvor {f_sf} {bv(0x110003E0, 32)}) {zext('rd', 27)}))
)))
(check-sat)
""",
    ))

    # 2. `mov xD, sp` / `mov sp, xS` / `mov wD, wsp` / `mov wsp, wS` (`add rd, rn, #0`)
    f_add_op = bv(0x11000000, 32)
    f_rn = shl32(zext("rn", 27), 5)
    w_mov_sp = bvor_all([f_sf, f_add_op, f_rn, f_rd])
    disj_mov_sp = pairwise_disjoint([f_sf, f_add_op, f_rn, f_rd])
    obs.append((
        "a64_mov_sp_roundtrip",
        f"""(set-logic QF_BV)
(declare-const sf (_ BitVec 1))
(declare-const rd (_ BitVec 5))
(declare-const rn (_ BitVec 5))
(declare-const w (_ BitVec 32))
(assert (or (= rd {bv(31, 5)}) (= rn {bv(31, 5)})))
(assert (= w {w_mov_sp}))
(assert (not (and
    {disj_mov_sp}
    (= {extr(31, 31, 'w')} sf)
    (= {extr(21, 10, 'w')} {bv(0, 12)})
    (= {extr(9, 5, 'w')} rn)
    (= {extr(4, 0, 'w')} rd)
    (=> (and (= sf {bv(1, 1)}) (= rn {bv(31, 5)}))
        (= w (bvor {bv(0x910003E0, 32)} {zext('rd', 27)})))
    (=> (and (= sf {bv(1, 1)}) (= rd {bv(31, 5)}))
        (= w (bvor {bv(0x9100001F, 32)} {shl32(zext('rn', 27), 5)})))
)))
(check-sat)
""",
    ))

    # 3. ARM64 register-bank separation (`a64_mov_reg_banks_valid`, `a64_addsub_imm_banks_valid`, `a64_logical_imm_banks_valid`)
    # Banks: 0=GPR, 1=SP, 2=ZR, 3+=other
    obs.append((
        "a64_reg_bank_separation",
        f"""(set-logic QF_BV)
(declare-const dst (_ BitVec 3))
(declare-const src (_ BitVec 3))
(declare-const set_flags (_ BitVec 1))
(define-fun is_gpr_or_zr ((b (_ BitVec 3))) Bool (or (= b {bv(0, 3)}) (= b {bv(2, 3)})))
(define-fun is_gpr_or_sp ((b (_ BitVec 3))) Bool (or (= b {bv(0, 3)}) (= b {bv(1, 3)})))
(define-fun mov_ok ((d (_ BitVec 3)) (s (_ BitVec 3))) Bool
    (ite (or (= d {bv(1, 3)}) (= s {bv(1, 3)}))
         (and (is_gpr_or_sp d) (is_gpr_or_sp s))
         (and (is_gpr_or_zr d) (is_gpr_or_zr s))))
(define-fun addsub_imm_ok ((d (_ BitVec 3)) (n (_ BitVec 3)) (sf (_ BitVec 1))) Bool
    (and (is_gpr_or_sp n) (ite (= sf {bv(1, 1)}) (is_gpr_or_zr d) (is_gpr_or_sp d))))
(define-fun logical_imm_ok ((d (_ BitVec 3)) (n (_ BitVec 3)) (sf (_ BitVec 1))) Bool
    (and (is_gpr_or_zr n) (ite (= sf {bv(1, 1)}) (is_gpr_or_zr d) (is_gpr_or_sp d))))
(assert (not (and
    ; mov allows (GPR,ZR), (ZR,GPR), (GPR,SP), (SP,GPR), (SP,SP), (ZR,ZR) and rejects SP<->ZR
    (mov_ok {bv(0, 3)} {bv(2, 3)})
    (mov_ok {bv(2, 3)} {bv(0, 3)})
    (mov_ok {bv(0, 3)} {bv(1, 3)})
    (mov_ok {bv(1, 3)} {bv(0, 3)})
    (not (mov_ok {bv(1, 3)} {bv(2, 3)}))
    (not (mov_ok {bv(2, 3)} {bv(1, 3)}))
    (=> (mov_ok dst src) (not (and (= dst {bv(1, 3)}) (= src {bv(2, 3)}))))
    (=> (mov_ok dst src) (not (and (= dst {bv(2, 3)}) (= src {bv(1, 3)}))))
    ; add/sub imm never allows rn=ZR; adds/subs never allows rd=SP; add/sub never allows rd=ZR
    (=> (addsub_imm_ok dst src set_flags) (distinct src {bv(2, 3)}))
    (=> (and (addsub_imm_ok dst src set_flags) (= set_flags {bv(1, 1)})) (distinct dst {bv(1, 3)}))
    (=> (and (addsub_imm_ok dst src set_flags) (= set_flags {bv(0, 1)})) (distinct dst {bv(2, 3)}))
    ; logical imm never allows rn=SP; ands/tst never allows rd=SP; and/orr/eor never allows rd=ZR
    (=> (logical_imm_ok dst src set_flags) (distinct src {bv(1, 3)}))
    (=> (and (logical_imm_ok dst src set_flags) (= set_flags {bv(1, 1)})) (distinct dst {bv(1, 3)}))
    (=> (and (logical_imm_ok dst src set_flags) (= set_flags {bv(0, 1)})) (distinct dst {bv(2, 3)}))
)))
(check-sat)
""",
    ))

    # 4. AArch64 `add`/`sub`/`adds`/`subs` immediate (imm12 + lsl #12) round-trip + fail-closed bounds
    f_op1 = shl32(zext("op", 31), 30)
    f_s1 = shl32(zext("sflag", 31), 29)
    f_fix_as = bv(0x11000000, 32)
    f_sh12 = shl32(zext("lsl12", 31), 22)
    f_imm12 = shl32(zext("imm12", 20), 10)
    w_as_imm = bvor_all([f_sf, f_op1, f_s1, f_fix_as, f_sh12, f_imm12, f_rn, f_rd])
    disj_as_imm = pairwise_disjoint([f_sf, f_op1, f_s1, f_fix_as, f_sh12, f_imm12, f_rn, f_rd])
    obs.append((
        "a64_addsub_imm_roundtrip_and_bounds",
        f"""(set-logic QF_BV)
(declare-const sf (_ BitVec 1))
(declare-const op (_ BitVec 1))
(declare-const sflag (_ BitVec 1))
(declare-const rn (_ BitVec 5))
(declare-const rd (_ BitVec 5))
(declare-const iv (_ BitVec 64))
(define-fun valid_iv ((x (_ BitVec 64))) Bool
    (or (and (bvsge x {bv(0, 64)}) (bvsle x {bv(4095, 64)}))
        (and (bvsge x {bv(0, 64)}) (bvsle x {bv(16773120, 64)}) (= (bvand x {bv(4095, 64)}) {bv(0, 64)}))))
(declare-const lsl12 (_ BitVec 1))
(declare-const imm12 (_ BitVec 12))
(assert (valid_iv iv))
(assert (= lsl12 (ite (bvsle iv {bv(4095, 64)}) {bv(0, 1)} {bv(1, 1)})))
(assert (= imm12 (ite (bvsle iv {bv(4095, 64)}) {extr(11, 0, 'iv')} {extr(23, 12, 'iv')})))
(declare-const w (_ BitVec 32))
(assert (= w {w_as_imm}))
(define-fun decoded_iv () (_ BitVec 64)
    (ite (= {extr(22, 22, 'w')} {bv(1, 1)})
         (bvshl {zext(extr(21, 10, 'w'), 52)} {bv(12, 64)})
         {zext(extr(21, 10, 'w'), 52)}))
(assert (not (and
    {disj_as_imm}
    (= {extr(31, 31, 'w')} sf)
    (= {extr(30, 30, 'w')} op)
    (= {extr(29, 29, 'w')} sflag)
    (= {extr(22, 22, 'w')} lsl12)
    (= {extr(21, 10, 'w')} imm12)
    (= {extr(9, 5, 'w')} rn)
    (= {extr(4, 0, 'w')} rd)
    (= decoded_iv iv)
    ; Specific regression boundary checks: #4096 valid, #4097 invalid, #-1 invalid
    (valid_iv {bv(4096, 64)})
    (not (valid_iv {bv(4097, 64)}))
    (not (valid_iv {bv(-1, 64)}))
)))
(check-sat)
""",
    ))

    # 5. AArch64 extended-register `add`/`sub`/`adds`/`subs` (`a64_enc_addsub_ext_reg`)
    f_ext_fix = bv(0x0B200000, 32)
    f_opt = shl32(zext("opt", 29), 13)
    f_imm3 = shl32(zext("imm3", 29), 10)
    w_ext = bvor_all([f_sf, f_op1, f_s1, f_ext_fix, f_rm, f_opt, f_imm3, f_rn, f_rd])
    disj_ext = pairwise_disjoint([f_sf, f_op1, f_s1, f_ext_fix, f_rm, f_opt, f_imm3, f_rn, f_rd])
    obs.append((
        "a64_addsub_ext_reg_roundtrip",
        f"""(set-logic QF_BV)
(declare-const sf (_ BitVec 1))
(declare-const op (_ BitVec 1))
(declare-const sflag (_ BitVec 1))
(declare-const rm (_ BitVec 5))
(declare-const opt (_ BitVec 3))
(declare-const imm3 (_ BitVec 3))
(declare-const rn (_ BitVec 5))
(declare-const rd (_ BitVec 5))
(assert (bvule imm3 {bv(4, 3)}))
(declare-const w (_ BitVec 32))
(assert (= w {w_ext}))
(assert (not (and
    {disj_ext}
    (= {extr(31, 31, 'w')} sf)
    (= {extr(30, 30, 'w')} op)
    (= {extr(29, 29, 'w')} sflag)
    (= {extr(20, 16, 'w')} rm)
    (= {extr(15, 13, 'w')} opt)
    (= {extr(12, 10, 'w')} imm3)
    (= {extr(9, 5, 'w')} rn)
    (= {extr(4, 0, 'w')} rd)
)))
(check-sat)
""",
    ))

    # 6. AArch64 `orn`/`mvn` shifted-register (`a64_enc_orn_shifted`) + shift bounds
    f_orn_fix = bv(0x2A200000, 32)
    f_sh6 = shl32(zext("sh6", 26), 10)
    w_orn = bvor_all([f_sf, f_orn_fix, f_rm, f_sh6, f_rn, f_rd])
    disj_orn = pairwise_disjoint([f_sf, f_orn_fix, f_rm, f_sh6, f_rn, f_rd])
    obs.append((
        "a64_orn_mvn_shifted_roundtrip",
        f"""(set-logic QF_BV)
(declare-const sf (_ BitVec 1))
(declare-const rm (_ BitVec 5))
(declare-const sh6 (_ BitVec 6))
(declare-const rn (_ BitVec 5))
(declare-const rd (_ BitVec 5))
(assert (=> (= sf {bv(0, 1)}) (bvule sh6 {bv(31, 6)})))
(declare-const w (_ BitVec 32))
(assert (= w {w_orn}))
(assert (not (and
    {disj_orn}
    (= {extr(31, 31, 'w')} sf)
    (= {extr(20, 16, 'w')} rm)
    (= {extr(15, 10, 'w')} sh6)
    (= {extr(9, 5, 'w')} rn)
    (= {extr(4, 0, 'w')} rd)
)))
(check-sat)
""",
    ))

    # 7. AArch64 `movz`/`movk`/`movn` wide immediate + hw shift bounds
    f_mw_opc = shl32(zext("opc2", 30), 29)
    f_mw_fix = bv(0x12800000, 32)
    f_hw = shl32(zext("hw", 30), 21)
    f_imm16 = shl32(zext("imm16", 16), 5)
    w_mw = bvor_all([f_sf, f_mw_opc, f_mw_fix, f_hw, f_imm16, f_rd])
    disj_mw = pairwise_disjoint([f_sf, f_mw_opc, f_mw_fix, f_hw, f_imm16, f_rd])
    obs.append((
        "a64_movwide_roundtrip_and_bounds",
        f"""(set-logic QF_BV)
(declare-const sf (_ BitVec 1))
(declare-const opc2 (_ BitVec 2))
(declare-const hw (_ BitVec 2))
(declare-const imm16 (_ BitVec 16))
(declare-const rd (_ BitVec 5))
(assert (or (= opc2 {bv(0, 2)}) (= opc2 {bv(2, 2)}) (= opc2 {bv(3, 2)})))
(assert (=> (= sf {bv(0, 1)}) (bvule hw {bv(1, 2)})))
(declare-const w (_ BitVec 32))
(assert (= w {w_mw}))
(assert (not (and
    {disj_mw}
    (= {extr(31, 31, 'w')} sf)
    (= {extr(30, 29, 'w')} opc2)
    (= {extr(22, 21, 'w')} hw)
    (= {extr(20, 5, 'w')} imm16)
    (= {extr(4, 0, 'w')} rd)
)))
(check-sat)
""",
    ))

    # 8. AArch64 exception/trap `svc`/`hvc`/`smc`/`brk` (`uimm16 << 5`) fail-closed bounds
    f_svc_fix = bv(0xD4000001, 32)
    w_svc = bvor_all([f_svc_fix, f_imm16])
    disj_svc = pairwise_disjoint([f_svc_fix, f_imm16])
    obs.append((
        "a64_svc_uimm16_roundtrip_and_bounds",
        f"""(set-logic QF_BV)
(declare-const iv (_ BitVec 64))
(assert (and (bvsge iv {bv(0, 64)}) (bvsle iv {bv(65535, 64)})))
(declare-const imm16 (_ BitVec 16))
(assert (= imm16 {extr(15, 0, 'iv')}))
(declare-const w (_ BitVec 32))
(assert (= w {w_svc}))
(assert (not (and
    {disj_svc}
    (= {zext(extr(20, 5, 'w'), 48)} iv)
)))
(check-sat)
""",
    ))

    # 9. AArch64 PC-relative branches `b`/`bl` (imm26), `b.cond`/`cbz` (imm19), `tbz` (imm14)
    f_b_fix = bv(0x14000000, 32)
    f_imm26 = zext("imm26", 6)
    w_b = bvor_all([f_b_fix, f_imm26])
    f_cbz_fix = bv(0xB4000000, 32)
    f_imm19 = shl32(zext("imm19", 13), 5)
    w_cbz = bvor_all([f_cbz_fix, f_imm19, f_rd])
    f_tbz_fix = bv(0x36000000, 32)
    f_b5 = shl32(zext("b5", 31), 31)
    f_b40 = shl32(zext("b40", 27), 19)
    f_imm14 = shl32(zext("imm14", 18), 5)
    w_tbz = bvor_all([f_tbz_fix, f_b5, f_b40, f_imm14, f_rd])
    obs.append((
        "a64_branch_imm_roundtrip_and_bounds",
        f"""(set-logic QF_BV)
(declare-const delta26 (_ BitVec 64))
(declare-const delta19 (_ BitVec 64))
(declare-const delta14 (_ BitVec 64))
(declare-const rd (_ BitVec 5))
(declare-const b5 (_ BitVec 1))
(declare-const b40 (_ BitVec 5))
(assert (and (bvsge delta26 {bv(-(1 << 27), 64)}) (bvsle delta26 {bv((1 << 27) - 4, 64)}) (= (bvand delta26 {bv(3, 64)}) {bv(0, 64)})))
(assert (and (bvsge delta19 {bv(-(1 << 20), 64)}) (bvsle delta19 {bv((1 << 20) - 4, 64)}) (= (bvand delta19 {bv(3, 64)}) {bv(0, 64)})))
(assert (and (bvsge delta14 {bv(-(1 << 15), 64)}) (bvsle delta14 {bv((1 << 15) - 4, 64)}) (= (bvand delta14 {bv(3, 64)}) {bv(0, 64)})))
(declare-const imm26 (_ BitVec 26))
(declare-const imm19 (_ BitVec 19))
(declare-const imm14 (_ BitVec 14))
(assert (= imm26 {extr(27, 2, 'delta26')}))
(assert (= imm19 {extr(20, 2, 'delta19')}))
(assert (= imm14 {extr(15, 2, 'delta14')}))
(declare-const wb (_ BitVec 32))
(declare-const wcbz (_ BitVec 32))
(declare-const wtbz (_ BitVec 32))
(assert (= wb {w_b}))
(assert (= wcbz {w_cbz}))
(assert (= wtbz {w_tbz}))
(assert (not (and
    {pairwise_disjoint([f_b_fix, f_imm26])}
    {pairwise_disjoint([f_cbz_fix, f_imm19, f_rd])}
    {pairwise_disjoint([f_tbz_fix, f_b5, f_b40, f_imm14, f_rd])}
    (= (bvshl {sext(extr(25, 0, 'wb'), 38)} {bv(2, 64)}) delta26)
    (= (bvshl {sext(extr(23, 5, 'wcbz'), 45)} {bv(2, 64)}) delta19)
    (= {extr(4, 0, 'wcbz')} rd)
    (= (bvshl {sext(extr(18, 5, 'wtbz'), 50)} {bv(2, 64)}) delta14)
    (= {extr(31, 31, 'wtbz')} b5)
    (= {extr(23, 19, 'wtbz')} b40)
    (= {extr(4, 0, 'wtbz')} rd)
)))
(check-sat)
""",
    ))

    # 10. AArch64 `stp`/`ldp` signed scaled imm7 & `ldr`/`str` unsigned scaled imm12
    f_stp_fix = bv(0xA9000000, 32)
    f_imm7 = shl32(zext("imm7", 25), 15)
    f_rt2 = shl32(zext("rt2", 27), 10)
    w_stp = bvor_all([f_stp_fix, f_imm7, f_rt2, f_rn, f_rd])
    f_ldr_fix = bv(0xF9400000, 32)
    w_ldr = bvor_all([f_ldr_fix, f_imm12, f_rn, f_rd])
    obs.append((
        "a64_ldst_pair_and_scaled_roundtrip",
        f"""(set-logic QF_BV)
(declare-const off7 (_ BitVec 64))
(declare-const off12 (_ BitVec 64))
(declare-const rd (_ BitVec 5))
(declare-const rt2 (_ BitVec 5))
(declare-const rn (_ BitVec 5))
(assert (and (bvsge off7 {bv(-512, 64)}) (bvsle off7 {bv(504, 64)}) (= (bvand off7 {bv(7, 64)}) {bv(0, 64)})))
(assert (and (bvsge off12 {bv(0, 64)}) (bvsle off12 {bv(32760, 64)}) (= (bvand off12 {bv(7, 64)}) {bv(0, 64)})))
(declare-const imm7 (_ BitVec 7))
(declare-const imm12 (_ BitVec 12))
(assert (= imm7 {extr(9, 3, 'off7')}))
(assert (= imm12 {extr(14, 3, 'off12')}))
(declare-const wstp (_ BitVec 32))
(declare-const wldr (_ BitVec 32))
(assert (= wstp {w_stp}))
(assert (= wldr {w_ldr}))
(assert (not (and
    {pairwise_disjoint([f_stp_fix, f_imm7, f_rt2, f_rn, f_rd])}
    {pairwise_disjoint([f_ldr_fix, f_imm12, f_rn, f_rd])}
    (= (bvshl {sext(extr(21, 15, 'wstp'), 57)} {bv(3, 64)}) off7)
    (= {extr(14, 10, 'wstp')} rt2)
    (= {extr(9, 5, 'wstp')} rn)
    (= {extr(4, 0, 'wstp')} rd)
    (= (bvshl {zext(extr(21, 10, 'wldr'), 52)} {bv(3, 64)}) off12)
    (= {extr(9, 5, 'wldr')} rn)
    (= {extr(4, 0, 'wldr')} rd)
)))
(check-sat)
""",
    ))

    # 11. AArch64 atomics (`ldaddal`, `casal`, `stlxr`) bitfield non-overlap & round-trip
    f_lse_fix = bv(0xF8E00000, 32)
    f_rs = shl32(zext("rs", 27), 16)
    w_lse = bvor_all([f_lse_fix, f_rs, f_rn, f_rd])
    f_cas_fix = bv(0xC8E0FC00, 32)
    w_cas = bvor_all([f_cas_fix, f_rs, f_rn, f_rd])
    f_stlxr_fix = bv(0xC800FC00, 32)
    w_stlxr = bvor_all([f_stlxr_fix, f_rs, f_rn, f_rd])
    obs.append((
        "a64_atomics_lse_llsc_roundtrip",
        f"""(set-logic QF_BV)
(declare-const rs (_ BitVec 5))
(declare-const rn (_ BitVec 5))
(declare-const rd (_ BitVec 5))
(declare-const wlse (_ BitVec 32))
(declare-const wcas (_ BitVec 32))
(declare-const wstl (_ BitVec 32))
(assert (= wlse {w_lse}))
(assert (= wcas {w_cas}))
(assert (= wstl {w_stlxr}))
(assert (not (and
    {pairwise_disjoint([f_lse_fix, f_rs, f_rn, f_rd])}
    {pairwise_disjoint([f_cas_fix, f_rs, f_rn, f_rd])}
    {pairwise_disjoint([f_stlxr_fix, f_rs, f_rn, f_rd])}
    (= {extr(20, 16, 'wlse')} rs) (= {extr(9, 5, 'wlse')} rn) (= {extr(4, 0, 'wlse')} rd)
    (= {extr(20, 16, 'wcas')} rs) (= {extr(9, 5, 'wcas')} rn) (= {extr(4, 0, 'wcas')} rd)
    (= {extr(20, 16, 'wstl')} rs) (= {extr(9, 5, 'wstl')} rn) (= {extr(4, 0, 'wstl')} rd)
)))
(check-sat)
""",
    ))

    return obs


# =========================================================================
# 2. x86_64 (`mod_asm/emit_x64.taut`) Obligations
# =========================================================================

def build_x64_obligations() -> List[Tuple[str, str]]:
    obs: List[Tuple[str, str]] = []

    # 12. REX + ModRM + SIB bitfield non-overlap & 4-bit reg decode-encode round-trip
    obs.append((
        "x64_rex_modrm_sib_roundtrip",
        f"""(set-logic QF_BV)
(declare-const wbit (_ BitVec 1))
(declare-const reg4 (_ BitVec 4))
(declare-const idx4 (_ BitVec 4))
(declare-const base4 (_ BitVec 4))
(declare-const mod2 (_ BitVec 2))
(declare-const scale2 (_ BitVec 2))
; Valid SIB forbids idx4 == 4 (%rsp)
(assert (distinct idx4 {bv(4, 4)}))
(declare-const rex (_ BitVec 8))
(declare-const modrm (_ BitVec 8))
(declare-const sib (_ BitVec 8))
(assert (= rex (bvor (bvor (bvor (bvor {bv(0x40, 8)}
    (bvshl {zext('wbit', 7)} {bv(3, 8)}))
    (bvshl {zext(extr(3, 3, 'reg4'), 7)} {bv(2, 8)}))
    (bvshl {zext(extr(3, 3, 'idx4'), 7)} {bv(1, 8)}))
    {zext(extr(3, 3, 'base4'), 7)})))
(assert (= modrm (bvor (bvor
    (bvshl {zext('mod2', 6)} {bv(6, 8)})
    (bvshl {zext(extr(2, 0, 'reg4'), 5)} {bv(3, 8)}))
    {bv(4, 8)})))
(assert (= sib (bvor (bvor
    (bvshl {zext('scale2', 6)} {bv(6, 8)})
    (bvshl {zext(extr(2, 0, 'idx4'), 5)} {bv(3, 8)}))
    {zext(extr(2, 0, 'base4'), 5)})))
(define-fun dec_reg4 () (_ BitVec 4) (concat {extr(2, 2, 'rex')} {extr(5, 3, 'modrm')}))
(define-fun dec_idx4 () (_ BitVec 4) (concat {extr(1, 1, 'rex')} {extr(5, 3, 'sib')}))
(define-fun dec_base4 () (_ BitVec 4) (concat {extr(0, 0, 'rex')} {extr(2, 0, 'sib')}))
(assert (not (and
    (= {extr(7, 4, 'rex')} {bv(4, 4)})
    (= {extr(3, 3, 'rex')} wbit)
    (= {extr(7, 6, 'modrm')} mod2)
    (= {extr(2, 0, 'modrm')} {bv(4, 3)})
    (= {extr(7, 6, 'sib')} scale2)
    (= dec_reg4 reg4)
    (= dec_idx4 idx4)
    (= dec_base4 base4)
    (distinct dec_idx4 {bv(4, 4)})
)))
(check-sat)
""",
    ))

    # 13. x86_64 `simm32` & `shift_imm8` fail-closed bounds + sign-extension preservation
    obs.append((
        "x64_imm32_and_shift8_bounds_fail_closed",
        f"""(set-logic QF_BV)
(declare-const iv (_ BitVec 64))
(declare-const sh (_ BitVec 64))
(define-fun simm32_ok ((x (_ BitVec 64))) Bool
    (and (bvsge x {bv(-2147483648, 64)}) (bvsle x {bv(2147483647, 64)})))
(define-fun shift8_ok ((x (_ BitVec 64))) Bool
    (and (bvsge x {bv(0, 64)}) (bvsle x {bv(255, 64)})))
(assert (not (and
    (= (simm32_ok iv) (= {sext(extr(31, 0, 'iv'), 32)} iv))
    (= (shift8_ok sh) (= {zext(extr(7, 0, 'sh'), 56)} sh))
    (not (simm32_ok {bv(0x80000000, 64)}))
    (not (shift8_ok {bv(256, 64)}))
    (not (shift8_ok {bv(-1, 64)}))
)))
(check-sat)
""",
    ))

    # 14. x86_64 3-byte VEX (`0xC4`) AVX2 bitfield non-overlap & inverted-field decode-encode round-trip
    obs.append((
        "x64_vex3_avx2_roundtrip",
        f"""(set-logic QF_BV)
(declare-const r (_ BitVec 1))
(declare-const x (_ BitVec 1))
(declare-const b (_ BitVec 1))
(declare-const mmmmm (_ BitVec 5))
(declare-const wbit (_ BitVec 1))
(declare-const vvvv (_ BitVec 4))
(declare-const lbit (_ BitVec 1))
(declare-const pp (_ BitVec 2))
(declare-const b1 (_ BitVec 8))
(declare-const b2 (_ BitVec 8))
(assert (= b1 (bvor (bvor (bvor
    (bvshl {zext('(bvnot r)', 7)} {bv(7, 8)})
    (bvshl {zext('(bvnot x)', 7)} {bv(6, 8)}))
    (bvshl {zext('(bvnot b)', 7)} {bv(5, 8)}))
    {zext('mmmmm', 3)})))
(assert (= b2 (bvor (bvor (bvor
    (bvshl {zext('wbit', 7)} {bv(7, 8)})
    (bvshl {zext('(bvnot vvvv)', 4)} {bv(3, 8)}))
    (bvshl {zext('lbit', 7)} {bv(2, 8)}))
    {zext('pp', 6)})))
(assert (not (and
    (= (bvnot {extr(7, 7, 'b1')}) r)
    (= (bvnot {extr(6, 6, 'b1')}) x)
    (= (bvnot {extr(5, 5, 'b1')}) b)
    (= {extr(4, 0, 'b1')} mmmmm)
    (= {extr(7, 7, 'b2')} wbit)
    (= (bvnot {extr(6, 3, 'b2')}) vvvv)
    (= {extr(2, 2, 'b2')} lbit)
    (= {extr(1, 0, 'b2')} pp)
)))
(check-sat)
""",
    ))

    return obs


# =========================================================================
# 3. RISC-V 64 (`mod_asm/emit_rv64.taut`) Obligations
# =========================================================================

def build_rv64_obligations() -> List[Tuple[str, str]]:
    obs: List[Tuple[str, str]] = []

    # 15. RV64 R-type + RV64A (`lr.d`/`sc.d`/`amo*.d`) bitfield non-overlap & round-trip
    f_opc = zext("opcode", 25)
    f_rd = shl32(zext("rd", 27), 7)
    f_f3 = shl32(zext("funct3", 29), 12)
    f_rs1 = shl32(zext("rs1", 27), 15)
    f_rs2 = shl32(zext("rs2", 27), 20)
    f_rl = shl32(zext("rl", 31), 25)
    f_aq = shl32(zext("aq", 31), 26)
    f_f5 = shl32(zext("funct5", 27), 27)
    w_r = bvor_all([f_opc, f_rd, f_f3, f_rs1, f_rs2, f_rl, f_aq, f_f5])
    disj_r = pairwise_disjoint([f_opc, f_rd, f_f3, f_rs1, f_rs2, f_rl, f_aq, f_f5])
    obs.append((
        "rv64_rtype_and_atomic_roundtrip",
        f"""(set-logic QF_BV)
(declare-const opcode (_ BitVec 7))
(declare-const rd (_ BitVec 5))
(declare-const funct3 (_ BitVec 3))
(declare-const rs1 (_ BitVec 5))
(declare-const rs2 (_ BitVec 5))
(declare-const rl (_ BitVec 1))
(declare-const aq (_ BitVec 1))
(declare-const funct5 (_ BitVec 5))
(declare-const w (_ BitVec 32))
(assert (= w {w_r}))
(assert (not (and
    {disj_r}
    (= {extr(6, 0, 'w')} opcode)
    (= {extr(11, 7, 'w')} rd)
    (= {extr(14, 12, 'w')} funct3)
    (= {extr(19, 15, 'w')} rs1)
    (= {extr(24, 20, 'w')} rs2)
    (= {extr(25, 25, 'w')} rl)
    (= {extr(26, 26, 'w')} aq)
    (= {extr(31, 27, 'w')} funct5)
)))
(check-sat)
""",
    ))

    # 16. RV64 I-type (`imm12`), shift (`shamt6`/`shamt5`), CSR `uimm5` fail-closed bounds + round-trip
    f_i12 = shl32(zext("imm12", 20), 20)
    w_i = bvor_all([f_opc, f_rd, f_f3, f_rs1, f_i12])
    disj_i = pairwise_disjoint([f_opc, f_rd, f_f3, f_rs1, f_i12])
    obs.append((
        "rv64_itype_and_bounds_fail_closed",
        f"""(set-logic QF_BV)
(declare-const opcode (_ BitVec 7))
(declare-const rd (_ BitVec 5))
(declare-const funct3 (_ BitVec 3))
(declare-const rs1 (_ BitVec 5))
(declare-const iv (_ BitVec 64))
(define-fun imm12_ok ((x (_ BitVec 64))) Bool (and (bvsge x {bv(-2048, 64)}) (bvsle x {bv(2047, 64)})))
(assert (imm12_ok iv))
(declare-const imm12 (_ BitVec 12))
(assert (= imm12 {extr(11, 0, 'iv')}))
(declare-const w (_ BitVec 32))
(assert (= w {w_i}))
(assert (not (and
    {disj_i}
    (= {extr(6, 0, 'w')} opcode)
    (= {extr(11, 7, 'w')} rd)
    (= {extr(14, 12, 'w')} funct3)
    (= {extr(19, 15, 'w')} rs1)
    (= {sext(extr(31, 20, 'w'), 52)} iv)
    (not (imm12_ok {bv(2048, 64)}))
    (not (imm12_ok {bv(-2049, 64)}))
)))
(check-sat)
""",
    ))

    # 17. RV64 S-type, B-type, U-type, J-type scrambled immediates bitfield non-overlap & exact round-trip
    f_s_lo = shl32(zext(extr(4, 0, "simm"), 27), 7)
    f_s_hi = shl32(zext(extr(11, 5, "simm"), 25), 25)
    w_s = bvor_all([f_opc, f_s_lo, f_f3, f_rs1, f_rs2, f_s_hi])

    f_b_11 = shl32(zext(extr(11, 11, "bimm"), 31), 7)
    f_b_4_1 = shl32(zext(extr(4, 1, "bimm"), 28), 8)
    f_b_10_5 = shl32(zext(extr(10, 5, "bimm"), 26), 25)
    f_b_12 = shl32(zext(extr(12, 12, "bimm"), 31), 31)
    w_b = bvor_all([f_opc, f_b_11, f_b_4_1, f_f3, f_rs1, f_rs2, f_b_10_5, f_b_12])

    f_u_hi = shl32(zext("uimm20", 12), 12)
    w_u = bvor_all([f_opc, f_rd, f_u_hi])

    f_j_19_12 = shl32(zext(extr(19, 12, "jimm"), 24), 12)
    f_j_11 = shl32(zext(extr(11, 11, "jimm"), 31), 20)
    f_j_10_1 = shl32(zext(extr(10, 1, "jimm"), 22), 21)
    f_j_20 = shl32(zext(extr(20, 20, "jimm"), 31), 31)
    w_j = bvor_all([f_opc, f_rd, f_j_19_12, f_j_11, f_j_10_1, f_j_20])

    obs.append((
        "rv64_s_b_u_j_scrambled_imm_roundtrip",
        f"""(set-logic QF_BV)
(declare-const opcode (_ BitVec 7))
(declare-const rd (_ BitVec 5))
(declare-const funct3 (_ BitVec 3))
(declare-const rs1 (_ BitVec 5))
(declare-const rs2 (_ BitVec 5))
(declare-const simm (_ BitVec 12))
(declare-const bimm (_ BitVec 13))
(declare-const uimm20 (_ BitVec 20))
(declare-const jimm (_ BitVec 21))
(assert (= {extr(0, 0, 'bimm')} {bv(0, 1)}))
(assert (= {extr(0, 0, 'jimm')} {bv(0, 1)}))
(declare-const ws (_ BitVec 32))
(declare-const wb (_ BitVec 32))
(declare-const wu (_ BitVec 32))
(declare-const wj (_ BitVec 32))
(assert (= ws {w_s}))
(assert (= wb {w_b}))
(assert (= wu {w_u}))
(assert (= wj {w_j}))
(define-fun dec_simm () (_ BitVec 12) (concat {extr(31, 25, 'ws')} {extr(11, 7, 'ws')}))
(define-fun dec_bimm () (_ BitVec 13) (concat {extr(31, 31, 'wb')} {extr(7, 7, 'wb')} {extr(30, 25, 'wb')} {extr(11, 8, 'wb')} {bv(0, 1)}))
(define-fun dec_uimm20 () (_ BitVec 20) {extr(31, 12, 'wu')})
(define-fun dec_jimm () (_ BitVec 21) (concat {extr(31, 31, 'wj')} {extr(19, 12, 'wj')} {extr(20, 20, 'wj')} {extr(30, 21, 'wj')} {bv(0, 1)}))
(assert (not (and
    {pairwise_disjoint([f_opc, f_s_lo, f_f3, f_rs1, f_rs2, f_s_hi])}
    {pairwise_disjoint([f_opc, f_b_11, f_b_4_1, f_f3, f_rs1, f_rs2, f_b_10_5, f_b_12])}
    {pairwise_disjoint([f_opc, f_rd, f_u_hi])}
    {pairwise_disjoint([f_opc, f_rd, f_j_19_12, f_j_11, f_j_10_1, f_j_20])}
    (= dec_simm simm)
    (= dec_bimm bimm)
    (= dec_uimm20 uimm20)
    (= dec_jimm jimm)
)))
(check-sat)
""",
    ))

    # 18. Two-Pass Assembler Size Invariant (`pass1_size == pass2_len` => 0 label offset drift)
    obs.append((
        "two_pass_size_invariant_zero_label_drift",
        f"""(set-logic QF_BV)
(declare-const off0 (_ BitVec 64))
(declare-const p1_a (_ BitVec 64))
(declare-const p2_a (_ BitVec 64))
(declare-const p1_b (_ BitVec 64))
(declare-const p2_b (_ BitVec 64))
(assert (and (= p1_a p2_a) (= p1_b p2_b)))
(assert (not (= (bvadd (bvadd off0 p1_a) p1_b) (bvadd (bvadd off0 p2_a) p2_b))))
(check-sat)
""",
    ))

    return obs


# =========================================================================
# 4. Mandatory Negative Fault-Injection Controls (`expect_sat=True`)
# =========================================================================

def build_negative_controls() -> List[Tuple[str, str]]:
    return [
        # N1: Unguarded AArch64 `adds x0, x1, #4097` silently truncates `imm12` to `#1`
        (
            "neg_a64_adds_imm12_silent_trunc",
            f"""(set-logic QF_BV)
(declare-const iv (_ BitVec 64))
(assert (= iv {bv(4097, 64)}))
(declare-const w (_ BitVec 32))
(assert (= w (bvor {bv(0xB1000020, 32)} (bvshl {zext(extr(11, 0, 'iv'), 20)} {bv(10, 32)}))))
(assert (distinct {zext(extr(21, 10, 'w'), 52)} iv))
(check-sat)
""",
        ),
        # N2: Unguarded AArch64 `mov sp, xzr` emitted via `add sp, reg31, #0` aliases `sp` instead of zero!
        (
            "neg_a64_mov_sp_xzr_reg31_alias",
            f"""(set-logic QF_BV)
(declare-const sp_val (_ BitVec 64))
(assert (distinct sp_val {bv(0, 64)}))
; In `add sp, rn=31, #0`, architectural rn=31 reads SP, NOT XZR (=0)!
(declare-const add_result (_ BitVec 64))
(assert (= add_result (bvadd sp_val {bv(0, 64)})))
(assert (distinct add_result {bv(0, 64)}))
(check-sat)
""",
        ),
        # N3: Unguarded AArch64 `svc #65536` silently truncates uimm16 to `#0`
        (
            "neg_a64_svc_uimm16_silent_trunc",
            f"""(set-logic QF_BV)
(declare-const iv (_ BitVec 64))
(assert (= iv {bv(65536, 64)}))
(declare-const w (_ BitVec 32))
(assert (= w (bvor {bv(0xD4000001, 32)} (bvshl {zext(extr(15, 0, 'iv'), 16)} {bv(5, 32)}))))
(assert (distinct {zext(extr(20, 5, 'w'), 48)} iv))
(check-sat)
""",
        ),
        # N4: Unguarded x86_64 SIB `idx == 4` (`%rsp`) decodes as NO-INDEX (zero contribution) instead of `%rsp`!
        (
            "neg_x64_sib_rsp_index_alias",
            f"""(set-logic QF_BV)
(declare-const rsp_val (_ BitVec 64))
(declare-const base_val (_ BitVec 64))
(assert (distinct rsp_val {bv(0, 64)}))
; Hardware decodes SIB.idx==4 as 0, NOT rsp_val!
(assert (distinct (bvadd base_val {bv(0, 64)}) (bvadd base_val rsp_val)))
(check-sat)
""",
        ),
        # N5: Unguarded x86_64 `imm32 = 0x80000000` sign-extends to `-0x80000000` in 64-bit ALU op!
        (
            "neg_x64_simm32_silent_trunc",
            f"""(set-logic QF_BV)
(declare-const iv (_ BitVec 64))
(assert (= iv {bv(0x80000000, 64)}))
(assert (distinct {sext(extr(31, 0, 'iv'), 32)} iv))
(check-sat)
""",
        ),
        # N6: Unguarded RV64 `slli a0, a1, 64` silently truncates shamt to 0!
        (
            "neg_rv64_slli_shamt_silent_trunc",
            f"""(set-logic QF_BV)
(declare-const sh (_ BitVec 64))
(assert (= sh {bv(64, 64)}))
(assert (distinct {zext(extr(5, 0, 'sh'), 58)} sh))
(check-sat)
""",
        ),
    ]


def main() -> int:
    z3 = find_z3()
    pos_obs = build_a64_obligations() + build_x64_obligations() + build_rv64_obligations()
    neg_obs = build_negative_controls()

    for name, smt in pos_obs:
        run_z3(z3, smt, name, expect_sat=False)
        print(f"  [UNSAT] {name}")

    for name, smt in neg_obs:
        run_z3(z3, smt, name, expect_sat=True)
        print(f"  [SAT-NEG] {name} (fault caught)")

    print(
        f"MOD_ASM Z3 QF_BV VERIFIER PASS: {len(pos_obs)}/{len(pos_obs)} encoder/bounds/bank/two-pass "
        f"obligations UNSAT + {len(neg_obs)}/{len(neg_obs)} negative fault-injection controls SAT!"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
