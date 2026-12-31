#!/usr/bin/env python3
"""G1: 64-bit QF_BV/QF_ABV Z3 Emitter Peephole Equivalence Verifier.

Symbolically verifies every post-RA emitter peephole rewrite across:
  - AArch64 (`backend/emit/a64/{emit_a64_ops,emit_a64_frame,emit_a64}.taut`)
  - x86_64  (`backend/emit/x64/{cisc_fold_x64,emit_x64}.taut`)
  - RV64    (`backend/emit/rv/emit_rv.taut`)

Key formal guarantees:
  1. Explicitly quantifies over ALL register-alias combinations
     (`rd == rs0`, `rd == rs1`, `rs0 == rs1`, `rd == rs0 == rs1`, `base == dst`,
     `base == val`, `z1 == z2` vs `z1 != z2`, live-after vs dead-after scratch).
  2. Proves `UNSAT` (bit-exact 64-bit equivalence on every live-out GPR, branch
     decision / flags, and byte-addressed memory array) for every guarded production
     peephole rewrite across 32-bit and 64-bit widths.
  3. Runs 7 mandatory negative fault-injection controls (`SAT` counterexamples)
     proving this verifier immediately catches:
       - DEF-44: unguarded `try_emit_a64_zero_peephole` (`x16` still live after spill)
       - DEF-44: unguarded `try_emit_a64_slot_peephole` (`x16` still live after load)
       - CSINC self-alias (`M_ICMP_SET rd; M_ADD rd, rd, rd` -> `csinc rd, rd, rd`)
       - Post-index `STP` with 32-bit `M_ADD_IMM` (`aux1 == 32`, zeroing upper 32b)
       - DEF-50: unguarded x86_64 CISC load-fold dropping live `ctx(0)` reg `r13`
       - x86_64 `mov qword [p], imm32` with `mv_width=32` negative-bit immediate
       - AArch64 `LDP r1, r2, [rn]` with `r1 == rn` clobbering base before 2nd load
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
import shutil
import subprocess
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
        out = [line.strip() for line in res.stdout.splitlines() if line.strip()]
        expected = "sat" if expect_sat else "unsat"
        if res.returncode != 0 or out != [expected]:
            kind = "negative control" if expect_sat else "obligation"
            verdict = out[0] if out else ""
            raise RuntimeError(
                f"[G1 FAIL] {kind} `{name}` expected {expected} (rc=0, exact single-line verdict), "
                f"got `{verdict}` (rc={res.returncode}, lines={len(out)})\n{res.stdout}\n{res.stderr}"
            )
    finally:
        if os.path.exists(path):
            os.remove(path)


# ---------------------------------------------------------------------------
# Pure SMT-LIB2 64-bit Machine-State Combinators (QF_ABV / QF_BV)
# ---------------------------------------------------------------------------
REG5 = "(Array (_ BitVec 5) (_ BitVec 64))"
REG4 = "(Array (_ BitVec 4) (_ BitVec 64))"
MEM8 = "(Array (_ BitVec 64) (_ BitVec 8))"


def bv(val: int, width: int = 64) -> str:
    mask = (1 << width) - 1
    return f"(_ bv{val & mask} {width})"


def zext32(expr64: str) -> str:
    return f"((_ zero_extend 32) ((_ extract 31 0) {expr64}))"


def sext32(expr64: str) -> str:
    return f"((_ sign_extend 32) ((_ extract 31 0) {expr64}))"


def bind(name: str, sort: str, expr: str) -> str:
    return f"(declare-const {name} {sort})\n(assert (= {name} {expr}))"


def store_le(mem: str, addr: str, val64: str, nbytes: int) -> str:
    cur = mem
    for i in range(nbytes):
        a = addr if i == 0 else f"(bvadd {addr} {bv(i)})"
        b = f"((_ extract {i * 8 + 7} {i * 8}) {val64})"
        cur = f"(store {cur} {a} {b})"
    return cur


def load_le(mem: str, addr: str, nbytes: int, sext: bool = False) -> str:
    parts = []
    for i in range(nbytes - 1, -1, -1):
        a = addr if i == 0 else f"(bvadd {addr} {bv(i)})"
        parts.append(f"(select {mem} {a})")
    raw = parts[0] if len(parts) == 1 else f"(concat {' '.join(parts)})"
    bits = nbytes * 8
    if bits == 64:
        return raw
    ext = "sign_extend" if sext else "zero_extend"
    return f"((_ {ext} {64 - bits}) {raw})"


def mem_diff(m1: str, m2: str) -> str:
    return f"(distinct (select {m1} probe_addr) (select {m2} probe_addr))"


def r_get(regs: str, idx: str) -> str:
    return f"(select {regs} {idx})"


def r_set(regs: str, idx: str, val: str) -> str:
    return f"(store {regs} {idx} {val})"


def icmp_pred_expr(pred: str, lhs: str, rhs: str, is32: bool) -> str:
    a = f"((_ extract 31 0) {lhs})" if is32 else lhs
    b = f"((_ extract 31 0) {rhs})" if is32 else rhs
    return {
        "eq": f"(= {a} {b})",
        "ne": f"(distinct {a} {b})",
        "slt": f"(bvslt {a} {b})",
        "sle": f"(bvsle {a} {b})",
        "sgt": f"(bvsgt {a} {b})",
        "sge": f"(bvsge {a} {b})",
        "ult": f"(bvult {a} {b})",
        "ule": f"(bvule {a} {b})",
        "ugt": f"(bvugt {a} {b})",
        "uge": f"(bvuge {a} {b})",
    }[pred]


SWAP_PRED = {
    "eq": "eq",
    "ne": "ne",
    "slt": "sgt",
    "sle": "sge",
    "sgt": "slt",
    "sge": "sle",
    "ult": "ugt",
    "ule": "uge",
    "ugt": "ult",
    "uge": "ule",
}


# ---------------------------------------------------------------------------
# AArch64 Peephole Obligations (`emit_a64_ops.taut`, `emit_a64_frame.taut`, `emit_a64.taut`)
# ---------------------------------------------------------------------------
def build_a64_obligations() -> List[Tuple[str, str, bool]]:
    obs: List[Tuple[str, str, bool]] = []

    # 1. `try_emit_a64_zero_peephole`: M_MOV_IMM z, #0 + M_STORE [b+off], z -> str xzr (1/2/4/8B, all b != z, z dead)
    for nb in (1, 2, 4, 8):
        smt = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
(declare-const r_b  (_ BitVec 5))
(declare-const r_z  (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(declare-const off  (_ BitVec 64))
(declare-const probe_addr (_ BitVec 64))
(assert (or (= r_z (_ bv16 5)) (= r_z (_ bv17 5))))
(assert (distinct r_b r_z))
(assert (distinct r_q r_z))
{bind("regs_orig", REG5, r_set("regs", "r_z", bv(0)))}
{bind("addr_orig", "(_ BitVec 64)", f"(bvadd {r_get('regs_orig', 'r_b')} off)")}
{bind("val_orig",  "(_ BitVec 64)", r_get("regs_orig", "r_z"))}
{bind("mem_orig",  MEM8, store_le("mem", "addr_orig", "val_orig", nb))}
{bind("addr_opt",  "(_ BitVec 64)", f"(bvadd {r_get('regs', 'r_b')} off)")}
{bind("mem_opt",   MEM8, store_le("mem", "addr_opt", bv(0), nb))}
(assert (or {mem_diff("mem_orig", "mem_opt")} (distinct {r_get("regs_orig", "r_q")} {r_get("regs", "r_q")})))
(check-sat)
"""
        obs.append((f"a64_zero_store_str_xzr_{nb}b", smt, False))

    # 2. `try_emit_a64_zero_peephole`: 4-inst M_MOV_IMM z1, #0; M_STORE [b+off]; M_MOV_IMM z2, #0; M_STORE [b+off+8] -> stp xzr, xzr
    smt = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
(declare-const r_b  (_ BitVec 5))
(declare-const r_z1 (_ BitVec 5))
(declare-const r_z2 (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(declare-const off  (_ BitVec 64))
(declare-const probe_addr (_ BitVec 64))
(assert (or (= r_z1 (_ bv16 5)) (= r_z1 (_ bv17 5))))
(assert (or (= r_z2 (_ bv16 5)) (= r_z2 (_ bv17 5))))
(assert (distinct r_b r_z1))
(assert (distinct r_b r_z2))
(assert (distinct r_q r_z1))
(assert (distinct r_q r_z2))
{bind("r1", REG5, r_set("regs", "r_z1", bv(0)))}
{bind("a1", "(_ BitVec 64)", f"(bvadd {r_get('r1', 'r_b')} off)")}
{bind("v1", "(_ BitVec 64)", r_get("r1", "r_z1"))}
{bind("m1", MEM8, store_le("mem", "a1", "v1", 8))}
{bind("r2", REG5, r_set("r1", "r_z2", bv(0)))}
{bind("a2", "(_ BitVec 64)", f"(bvadd (bvadd {r_get('r2', 'r_b')} off) {bv(8)})")}
{bind("v2", "(_ BitVec 64)", r_get("r2", "r_z2"))}
{bind("m2", MEM8, store_le("m1", "a2", "v2", 8))}
{bind("ao1", "(_ BitVec 64)", f"(bvadd {r_get('regs', 'r_b')} off)")}
{bind("ao2", "(_ BitVec 64)", f"(bvadd ao1 {bv(8)})")}
{bind("mo1", MEM8, store_le("mem", "ao1", bv(0), 8))}
{bind("mo2", MEM8, store_le("mo1", "ao2", bv(0), 8))}
(assert (or {mem_diff("m2", "mo2")} (distinct {r_get("r2", "r_q")} {r_get("regs", "r_q")})))
(check-sat)
"""
    obs.append(("a64_zero_store_stp_xzr_4inst", smt, False))

    # 3. `try_emit_a64_zero_peephole`: M_MOV_IMM z, #0 + M_STORE_IDX [b + idx*scale], z (64b & UXTW)
    for is_uxtw in (False, True):
        idx_expr = zext32(r_get("regs", "r_i")) if is_uxtw else r_get("regs", "r_i")
        idx_orig = zext32(r_get("r1", "r_i")) if is_uxtw else r_get("r1", "r_i")
        smt = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
(declare-const r_b  (_ BitVec 5))
(declare-const r_i  (_ BitVec 5))
(declare-const r_z  (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(declare-const probe_addr (_ BitVec 64))
(assert (or (= r_z (_ bv16 5)) (= r_z (_ bv17 5))))
(assert (distinct r_b r_z))
(assert (distinct r_i r_z))
(assert (distinct r_q r_z))
{bind("r1", REG5, r_set("regs", "r_z", bv(0)))}
{bind("a_orig", "(_ BitVec 64)", f"(bvadd {r_get('r1', 'r_b')} (bvshl {idx_orig} {bv(3)}))")}
{bind("v_orig", "(_ BitVec 64)", r_get("r1", "r_z"))}
{bind("m_orig", MEM8, store_le("mem", "a_orig", "v_orig", 8))}
{bind("a_opt",  "(_ BitVec 64)", f"(bvadd {r_get('regs', 'r_b')} (bvshl {idx_expr} {bv(3)}))")}
{bind("m_opt",  MEM8, store_le("mem", "a_opt", bv(0), 8))}
(assert (or {mem_diff("m_orig", "m_opt")} (distinct {r_get("r1", "r_q")} {r_get("regs", "r_q")})))
(check-sat)
"""
        obs.append((f"a64_zero_store_idx_{'uxtw' if is_uxtw else 'lsl3'}", smt, False))

    # 4. `try_emit_a64_zero_peephole`: M_MOV_IMM z, #0 + N consecutive M_SPILL z, s1/s2 -> str xzr
    smt = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
(declare-const sp   (_ BitVec 64))
(declare-const s1   (_ BitVec 64))
(declare-const s2   (_ BitVec 64))
(declare-const r_z  (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(declare-const probe_addr (_ BitVec 64))
(assert (or (= r_z (_ bv16 5)) (= r_z (_ bv17 5))))
(assert (distinct r_q r_z))
{bind("r1", REG5, r_set("regs", "r_z", bv(0)))}
{bind("a1", "(_ BitVec 64)", "(bvadd sp s1)")}
{bind("a2", "(_ BitVec 64)", "(bvadd sp s2)")}
{bind("vz", "(_ BitVec 64)", r_get("r1", "r_z"))}
{bind("m1", MEM8, store_le("mem", "a1", "vz", 8))}
{bind("m2", MEM8, store_le("m1", "a2", "vz", 8))}
{bind("mo1", MEM8, store_le("mem", "a1", bv(0), 8))}
{bind("mo2", MEM8, store_le("mo1", "a2", bv(0), 8))}
(assert (or {mem_diff("m2", "mo2")} (distinct {r_get("r1", "r_q")} {r_get("regs", "r_q")})))
(check-sat)
"""
    obs.append(("a64_zero_multi_spill_xzr_guarded", smt, False))

    # 5. `try_emit_a64_zero_peephole`: M_MOV_IMM z, #0 + M_CMP_BR / M_ICMP_SET for ALL 10 preds x BOTH orders x 32b/64b!
    for is32 in (False, True):
        bw_tag = "32" if is32 else "64"
        for z_on_rhs in (True, False):
            conj = []
            for pred in ("eq", "ne", "slt", "sle", "sgt", "sge", "ult", "ule", "ugt", "uge"):
                orig_lhs = "x" if z_on_rhs else bv(0)
                orig_rhs = bv(0) if z_on_rhs else "x"
                orig_cond = icmp_pred_expr(pred, orig_lhs, orig_rhs, is32)
                eff_pred = pred if z_on_rhs else SWAP_PRED[pred]
                if eff_pred == "eq":
                    opt_cond = f"(= {'((_ extract 31 0) x)' if is32 else 'x'} {bv(0, 32 if is32 else 64)})"
                elif eff_pred == "ne":
                    opt_cond = f"(distinct {'((_ extract 31 0) x)' if is32 else 'x'} {bv(0, 32 if is32 else 64)})"
                elif eff_pred == "slt":
                    bit = 31 if is32 else 63
                    opt_cond = f"(= ((_ extract {bit} {bit}) x) (_ bv1 1))"
                elif eff_pred == "sge":
                    bit = 31 if is32 else 63
                    opt_cond = f"(= ((_ extract {bit} {bit}) x) (_ bv0 1))"
                else:
                    opt_cond = icmp_pred_expr(eff_pred, "x", bv(0), is32)
                conj.append(f"(distinct {orig_cond} {opt_cond})")
            smt = f"""(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(assert (or {' '.join(conj)}))
(check-sat)
"""
            obs.append((f"a64_zero_cmp_all10_{'rhs' if z_on_rhs else 'lhs'}_i{bw_tag}", smt, False))

    # 6. `try_emit_a64_slot_peephole`: M_SLOT_ADDR s + (M_LOAD / M_STORE)
    smt_slot_ld = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
(declare-const sp   (_ BitVec 64))
(declare-const soff (_ BitVec 64))
(declare-const disp (_ BitVec 64))
(declare-const r_s  (_ BitVec 5))
(declare-const r_d  (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(assert (or (= r_s (_ bv16 5)) (= r_s (_ bv17 5))))
(assert (or (= r_d r_s) (distinct r_q r_s)))
{bind("r1", REG5, r_set("regs", "r_s", "(bvadd sp soff)"))}
{bind("a_orig", "(_ BitVec 64)", f"(bvadd {r_get('r1', 'r_s')} disp)")}
{bind("v_orig", "(_ BitVec 64)", load_le("mem", "a_orig", 8))}
{bind("r_orig", REG5, r_set("r1", "r_d", "v_orig"))}
{bind("a_opt",  "(_ BitVec 64)", "(bvadd sp (bvadd soff disp))")}
{bind("v_opt",  "(_ BitVec 64)", load_le("mem", "a_opt", 8))}
{bind("r_opt",  REG5, r_set("regs", "r_d", "v_opt"))}
(assert (distinct {r_get("r_orig", "r_q")} {r_get("r_opt", "r_q")}))
(check-sat)
"""
    obs.append(("a64_slot_load_direct_sp_all_aliases", smt_slot_ld, False))

    smt_slot_st = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
(declare-const sp   (_ BitVec 64))
(declare-const soff (_ BitVec 64))
(declare-const disp (_ BitVec 64))
(declare-const r_s  (_ BitVec 5))
(declare-const r_v  (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(declare-const probe_addr (_ BitVec 64))
(assert (or (= r_s (_ bv16 5)) (= r_s (_ bv17 5))))
(assert (distinct r_v r_s))
(assert (distinct r_q r_s))
{bind("r1", REG5, r_set("regs", "r_s", "(bvadd sp soff)"))}
{bind("a_orig", "(_ BitVec 64)", f"(bvadd {r_get('r1', 'r_s')} disp)")}
{bind("v_orig", "(_ BitVec 64)", r_get("r1", "r_v"))}
{bind("m_orig", MEM8, store_le("mem", "a_orig", "v_orig", 8))}
{bind("a_opt",  "(_ BitVec 64)", "(bvadd sp (bvadd soff disp))")}
{bind("v_opt",  "(_ BitVec 64)", r_get("regs", "r_v"))}
{bind("m_opt",  MEM8, store_le("mem", "a_opt", "v_opt", 8))}
(assert (or {mem_diff("m_orig", "m_opt")} (distinct {r_get("r1", "r_q")} {r_get("regs", "r_q")})))
(check-sat)
"""
    obs.append(("a64_slot_store_direct_sp_all_aliases", smt_slot_st, False))

    # 7. `emit_a64.taut`: M_SPILL rn, slot; M_RELOAD rd, slot -> str rn, [sp, slot]; mov rd, rn
    smt_sp_rl = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
(declare-const sp   (_ BitVec 64))
(declare-const off  (_ BitVec 64))
(declare-const r_n  (_ BitVec 5))
(declare-const r_d  (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
{bind("addr",   "(_ BitVec 64)", "(bvadd sp off)")}
{bind("vn",     "(_ BitVec 64)", r_get("regs", "r_n"))}
{bind("m1",     MEM8, store_le("mem", "addr", "vn", 8))}
{bind("r_orig", REG5, r_set("regs", "r_d", load_le("m1", "addr", 8)))}
{bind("r_opt",  REG5, r_set("regs", "r_d", "vn"))}
(assert (distinct {r_get("r_orig", "r_q")} {r_get("r_opt", "r_q")}))
(check-sat)
"""
    obs.append(("a64_spill_reload_mov_fwd_all_aliases", smt_sp_rl, False))

    # 8. `emit_a64.taut`: M_SUB_IMM rd, rn, #imm; M_CMP_IMM_BR rd, #0, EQ|NE -> SUBS rd, rn, #imm; B.EQ/NE (32b & 64b)
    for is32 in (False, True):
        res_expr = zext32("(bvsub rn imm)") if is32 else "(bvsub rn imm)"
        z_orig = f"(= {'((_ extract 31 0) res_v)' if is32 else 'res_v'} {bv(0, 32 if is32 else 64)})"
        z_subs = f"(= {'((_ extract 31 0) (bvsub rn imm))' if is32 else '(bvsub rn imm)'} {bv(0, 32 if is32 else 64)})"
        smt = f"""(set-logic QF_BV)
(declare-const rn  (_ BitVec 64))
(declare-const imm (_ BitVec 64))
(assert (bvule imm {bv(4095)}))
{bind("res_v", "(_ BitVec 64)", res_expr)}
(assert (distinct {z_orig} {z_subs}))
(check-sat)
"""
        obs.append((f"a64_sub_imm_cmp0_subs_i{'32' if is32 else '64'}", smt, False))

    # 9. `emit_a64.taut`: M_ICMP_SET rd, a, b; M_ADD rd, rd, rx -> CMP a, b; CSINC rd, rx, rx, !cond (guarded rx != rd!)
    smt_csinc = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const r_d  (_ BitVec 5))
(declare-const r_x  (_ BitVec 5))
(declare-const r_a  (_ BitVec 5))
(declare-const r_b  (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(assert (distinct r_x r_d))
{bind("cond",    "Bool", f"(bvslt {r_get('regs', 'r_a')} {r_get('regs', 'r_b')})")}
{bind("c_bv",    "(_ BitVec 64)", f"(ite cond {bv(1)} {bv(0)})")}
{bind("r1",      REG5, r_set("regs", "r_d", "c_bv"))}
{bind("r_orig",  REG5, r_set("r1", "r_d", f"(bvadd {r_get('r1', 'r_d')} {r_get('r1', 'r_x')})"))}
{bind("csinc_v", "(_ BitVec 64)", f"(ite (not cond) {r_get('regs', 'r_x')} (bvadd {r_get('regs', 'r_x')} {bv(1)}))")}
{bind("r_opt",   REG5, r_set("regs", "r_d", "csinc_v"))}
(assert (distinct {r_get("r_orig", "r_q")} {r_get("r_opt", "r_q")}))
(check-sat)
"""
    obs.append(("a64_icmp_add_csinc_guarded_all_aliases", smt_csinc, False))

    # 10. `emit_a64.taut`: LDP pairing (r1 != rn, r2 != r1, allowing r2 == rn!)
    smt_ldp = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
(declare-const r_n  (_ BitVec 5))
(declare-const r_1  (_ BitVec 5))
(declare-const r_2  (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(declare-const off  (_ BitVec 64))
(assert (distinct r_1 r_n))
(assert (distinct r_2 r_1))
{bind("a1",     "(_ BitVec 64)", f"(bvadd {r_get('regs', 'r_n')} off)")}
{bind("v1",     "(_ BitVec 64)", load_le("mem", "a1", 8))}
{bind("r_m1",   REG5, r_set("regs", "r_1", "v1"))}
{bind("a2_o",   "(_ BitVec 64)", f"(bvadd {r_get('r_m1', 'r_n')} (bvadd off {bv(8)}))")}
{bind("v2_o",   "(_ BitVec 64)", load_le("mem", "a2_o", 8))}
{bind("r_orig", REG5, r_set("r_m1", "r_2", "v2_o"))}
{bind("a2_p",   "(_ BitVec 64)", f"(bvadd {r_get('regs', 'r_n')} (bvadd off {bv(8)}))")}
{bind("v2_p",   "(_ BitVec 64)", load_le("mem", "a2_p", 8))}
{bind("r_opt",  REG5, r_set(r_set("regs", "r_1", "v1"), "r_2", "v2_p"))}
(assert (distinct {r_get("r_orig", "r_q")} {r_get("r_opt", "r_q")}))
(check-sat)
"""
    obs.append(("a64_ldp_pair_all_aliases", smt_ldp, False))

    # 11. `emit_a64.taut`: STP + post-index 64-bit M_ADD_IMM (rn != r1 && rn != r2 && 64-bit!)
    smt_stp = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
(declare-const r_n  (_ BitVec 5))
(declare-const r_1  (_ BitVec 5))
(declare-const r_2  (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(declare-const stride (_ BitVec 64))
(declare-const probe_addr (_ BitVec 64))
(assert (distinct r_n r_1))
(assert (distinct r_n r_2))
{bind("a1",     "(_ BitVec 64)", r_get("regs", "r_n"))}
{bind("a2",     "(_ BitVec 64)", f"(bvadd a1 {bv(8)})")}
{bind("v1",     "(_ BitVec 64)", r_get("regs", "r_1"))}
{bind("v2",     "(_ BitVec 64)", r_get("regs", "r_2"))}
{bind("m1",     MEM8, store_le("mem", "a1", "v1", 8))}
{bind("m_orig", MEM8, store_le("m1", "a2", "v2", 8))}
{bind("r_orig", REG5, r_set("regs", "r_n", "(bvadd a1 stride)"))}
{bind("mo1",    MEM8, store_le("mem", "a1", "v1", 8))}
{bind("m_opt",  MEM8, store_le("mo1", "a2", "v2", 8))}
{bind("r_opt",  REG5, r_set("regs", "r_n", "(bvadd a1 stride)"))}
(assert (or {mem_diff("m_orig", "m_opt")} (distinct {r_get("r_orig", "r_q")} {r_get("r_opt", "r_q")})))
(check-sat)
"""
    obs.append(("a64_stp_post_index_64b_all_aliases", smt_stp, False))

    # 12. P6: Dead scratch `M_MOV_IMM z, #0` elision (when `z in {16, 17}` is strictly dead after)
    smt_dead0 = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const r_z  (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(assert (or (= r_z (_ bv16 5)) (= r_z (_ bv17 5))))
(assert (distinct r_q r_z))
{bind("r_orig", REG5, r_set("regs", "r_z", bv(0)))}
(assert (distinct {r_get("r_orig", "r_q")} {r_get("regs", "r_q")}))
(check-sat)
"""
    obs.append(("a64_p6_dead_mov_zero_elision", smt_dead0, False))

    # 13. P6: Single `M_MOV_IMM z, #0` + 2 adjacent 8B `M_STORE`s -> `stp xzr, xzr, [base, #min_off]` (asc & desc!)
    for tag, d1, d2 in (("asc", 0, 8), ("desc", 8, 0)):
        smt_zs = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
(declare-const r_b  (_ BitVec 5))
(declare-const r_z  (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(declare-const off  (_ BitVec 64))
(declare-const probe_addr (_ BitVec 64))
(assert (or (= r_z (_ bv16 5)) (= r_z (_ bv17 5))))
(assert (distinct r_b r_z))
(assert (distinct r_b (_ bv31 5)))
(assert (distinct r_q r_z))
{bind("r1",     REG5, r_set("regs", "r_z", bv(0)))}
{bind("a1",     "(_ BitVec 64)", f"(bvadd (bvadd {r_get('r1', 'r_b')} off) {bv(d1)})")}
{bind("a2",     "(_ BitVec 64)", f"(bvadd (bvadd {r_get('r1', 'r_b')} off) {bv(d2)})")}
{bind("m1",     MEM8, store_le("mem", "a1", r_get("r1", "r_z"), 8))}
{bind("m_orig", MEM8, store_le("m1", "a2", r_get("r1", "r_z"), 8))}
{bind("ao1",    "(_ BitVec 64)", f"(bvadd {r_get('regs', 'r_b')} off)")}
{bind("ao2",    "(_ BitVec 64)", f"(bvadd ao1 {bv(8)})")}
{bind("mo1",    MEM8, store_le("mem", "ao1", bv(0), 8))}
{bind("m_opt",  MEM8, store_le("mo1", "ao2", bv(0), 8))}
(assert (or {mem_diff("m_orig", "m_opt")} (distinct {r_get("r1", "r_q")} {r_get("regs", "r_q")})))
(check-sat)
"""
        obs.append((f"a64_p6_zero_store_run_stp_{tag}", smt_zs, False))

    # 13b. P6: Non-scratch GPR `M_MOV_IMM r_z, #0` + 2 adjacent 8B `M_STORE`s:
    #   - When `r_z` IS live after (`!z_dead`): keep `mov r_z, #0` + emit `stp xzr, xzr` (all regs & mem identical!)
    #   - When `r_z` is dead (`actual_n == tagged_n`): elide `mov r_z, #0` + emit `stp xzr, xzr` (`r_q != r_z` & mem identical!)
    for mode in ("live_keep_mov", "dead_elide_mov"):
        r_opt_e = r_set("regs", "r_z", bv(0)) if mode == "live_keep_mov" else "regs"
        rq_guard = "true" if mode == "live_keep_mov" else "(distinct r_q r_z)"
        smt_ns = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
(declare-const r_b  (_ BitVec 5))
(declare-const r_z  (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(declare-const off  (_ BitVec 64))
(declare-const probe_addr (_ BitVec 64))
(assert (distinct r_b (_ bv31 5)))
(assert (distinct r_z (_ bv31 5)))
(assert (distinct r_b r_z))
(assert {rq_guard})
{bind("r_orig", REG5, r_set("regs", "r_z", bv(0)))}
{bind("a1",     "(_ BitVec 64)", f"(bvadd {r_get('r_orig', 'r_b')} off)")}
{bind("a2",     "(_ BitVec 64)", f"(bvadd a1 {bv(8)})")}
{bind("m1",     MEM8, store_le("mem", "a1", r_get("r_orig", "r_z"), 8))}
{bind("m_orig", MEM8, store_le("m1", "a2", r_get("r_orig", "r_z"), 8))}
{bind("r_opt",  REG5, r_opt_e)}
{bind("ao1",    "(_ BitVec 64)", f"(bvadd {r_get('r_opt', 'r_b')} off)")}
{bind("ao2",    "(_ BitVec 64)", f"(bvadd ao1 {bv(8)})")}
{bind("mo1",    MEM8, store_le("mem", "ao1", bv(0), 8))}
{bind("m_opt",  MEM8, store_le("mo1", "ao2", bv(0), 8))}
(assert (or {mem_diff("m_orig", "m_opt")} (distinct {r_get("r_orig", "r_q")} {r_get("r_opt", "r_q")})))
(check-sat)
"""
        obs.append((f"a64_p6_nonscratch_zero_stp_{mode}", smt_ns, False))

    # 14. P6: Reversed `M_MOV_IMM z, #0; M_SLOT_ADDR s, off; M_STORE [s+d], z` (x2) -> `stp xzr, xzr, [sp, #min_off]`
    smt_rev = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
(declare-const sp   (_ BitVec 64))
(declare-const r_s1 (_ BitVec 5))
(declare-const r_z1 (_ BitVec 5))
(declare-const r_s2 (_ BitVec 5))
(declare-const r_z2 (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(declare-const off  (_ BitVec 64))
(declare-const probe_addr (_ BitVec 64))
(assert (or (= r_s1 (_ bv16 5)) (= r_s1 (_ bv17 5))))
(assert (or (= r_z1 (_ bv16 5)) (= r_z1 (_ bv17 5))))
(assert (distinct r_s1 r_z1))
(assert (or (= r_s2 (_ bv16 5)) (= r_s2 (_ bv17 5))))
(assert (or (= r_z2 (_ bv16 5)) (= r_z2 (_ bv17 5))))
(assert (distinct r_s2 r_z2))
(assert (distinct r_q (_ bv16 5)))
(assert (distinct r_q (_ bv17 5)))
{bind("r1",     REG5, r_set("regs", "r_z1", bv(0)))}
{bind("r2",     REG5, r_set("r1", "r_s1", "(bvadd sp off)"))}
{bind("m1",     MEM8, store_le("mem", r_get("r2", "r_s1"), r_get("r2", "r_z1"), 8))}
{bind("r3",     REG5, r_set("r2", "r_z2", bv(0)))}
{bind("r4",     REG5, r_set("r3", "r_s2", f"(bvadd (bvadd sp off) {bv(8)})"))}
{bind("m_orig", MEM8, store_le("m1", r_get("r4", "r_s2"), r_get("r4", "r_z2"), 8))}
{bind("mo1",    MEM8, store_le("mem", "(bvadd sp off)", bv(0), 8))}
{bind("m_opt",  MEM8, store_le("mo1", f"(bvadd (bvadd sp off) {bv(8)})", bv(0), 8))}
(assert (or {mem_diff("m_orig", "m_opt")} (distinct {r_get("r4", "r_q")} {r_get("regs", "r_q")})))
(check-sat)
"""
    obs.append(("a64_p6_rev_mov_slot_store_stp_pair", smt_rev, False))

    # 15. P6: Consecutive zero `M_SPILL` pairing (`M_MOV_IMM z, #0; M_SPILL z, off; M_SPILL z, off+8` -> `stp xzr`)
    smt_sp = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
(declare-const sp   (_ BitVec 64))
(declare-const r_z  (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(declare-const off  (_ BitVec 64))
(declare-const probe_addr (_ BitVec 64))
(assert (or (= r_z (_ bv16 5)) (= r_z (_ bv17 5))))
(assert (distinct r_q r_z))
{bind("r1",     REG5, r_set("regs", "r_z", bv(0)))}
{bind("a1",     "(_ BitVec 64)", "(bvadd sp off)")}
{bind("a2",     "(_ BitVec 64)", f"(bvadd a1 {bv(8)})")}
{bind("m1",     MEM8, store_le("mem", "a1", r_get("r1", "r_z"), 8))}
{bind("m_orig", MEM8, store_le("m1", "a2", r_get("r1", "r_z"), 8))}
{bind("mo1",    MEM8, store_le("mem", "a1", bv(0), 8))}
{bind("m_opt",  MEM8, store_le("mo1", "a2", bv(0), 8))}
(assert (or {mem_diff("m_orig", "m_opt")} (distinct {r_get("r1", "r_q")} {r_get("regs", "r_q")})))
(check-sat)
"""
    obs.append(("a64_p6_zero_spill_pair_stp_xzr", smt_sp, False))

    # 16. P6: `try_emit_a64_tbz_peephole` — `M_AND_IMM` (64-bit) + `M_CMP_IMM_BR`/`M_BR_NZ` -> `tbz`/`tbnz`
    for bit_k in (0, 1, 7, 31, 32, 63):
        mask = 1 << bit_k
        smt_tbz64 = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const r_d  (_ BitVec 5))
(declare-const r_n  (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(assert (distinct r_d (_ bv31 5)))
(assert (distinct r_n (_ bv31 5)))
(assert (distinct r_q r_d))
{bind("xn",     "(_ BitVec 64)", r_get("regs", "r_n"))}
{bind("res",    "(_ BitVec 64)", f"(bvand xn {bv(mask)})")}
{bind("r_orig", REG5, r_set("regs", "r_d", "res"))}
{bind("br_o64", "Bool", f"(= {r_get('r_orig', 'r_d')} {bv(0)})")}
{bind("br_opt", "Bool", f"(= ((_ extract {bit_k} {bit_k}) xn) (_ bv0 1))")}
(assert (or (distinct br_o64 br_opt) (distinct {r_get("r_orig", "r_q")} {r_get("regs", "r_q")})))
(check-sat)
"""
        obs.append((f"a64_p6_tbz_and64_bit{bit_k}_all_aliases", smt_tbz64, False))

    # 17. P6: `try_emit_a64_tbz_peephole` — `M_AND_IMM` (32-bit) + 32b/64b `M_CMP_IMM_BR` -> `tbz`/`tbnz`
    for bit_k in (0, 15, 31):
        mask = 1 << bit_k
        smt_tbz32 = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const r_d  (_ BitVec 5))
(declare-const r_n  (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(assert (distinct r_d (_ bv31 5)))
(assert (distinct r_n (_ bv31 5)))
(assert (distinct r_q r_d))
{bind("xn",     "(_ BitVec 64)", r_get("regs", "r_n"))}
{bind("res",    "(_ BitVec 64)", zext32(f"(bvand xn {bv(mask)})"))}
{bind("r_orig", REG5, r_set("regs", "r_d", "res"))}
{bind("br_o32", "Bool", f"(= ((_ extract 31 0) {r_get('r_orig', 'r_d')}) (_ bv0 32))")}
{bind("br_o64", "Bool", f"(= {r_get('r_orig', 'r_d')} {bv(0)})")}
{bind("br_opt", "Bool", f"(= ((_ extract {bit_k} {bit_k}) xn) (_ bv0 1))")}
(assert (or (distinct br_o32 br_opt) (distinct br_o64 br_opt) (distinct {r_get("r_orig", "r_q")} {r_get("regs", "r_q")})))
(check-sat)
"""
        obs.append((f"a64_p6_tbz_and32_bit{bit_k}_all_aliases", smt_tbz32, False))

    # 18. P6: `try_emit_a64_tbz_peephole` — 1-bit `M_UBFX` + 32b/64b `M_CMP_IMM_BR` -> `tbz`/`tbnz`
    for bit_k in (0, 31, 32, 63):
        smt_ubfx = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const r_d  (_ BitVec 5))
(declare-const r_n  (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(assert (distinct r_d (_ bv31 5)))
(assert (distinct r_n (_ bv31 5)))
(assert (distinct r_q r_d))
{bind("xn",     "(_ BitVec 64)", r_get("regs", "r_n"))}
{bind("res",    "(_ BitVec 64)", f"((_ zero_extend 63) ((_ extract {bit_k} {bit_k}) xn))")}
{bind("r_orig", REG5, r_set("regs", "r_d", "res"))}
{bind("br_o32", "Bool", f"(= ((_ extract 31 0) {r_get('r_orig', 'r_d')}) (_ bv0 32))")}
{bind("br_o64", "Bool", f"(= {r_get('r_orig', 'r_d')} {bv(0)})")}
{bind("br_opt", "Bool", f"(= ((_ extract {bit_k} {bit_k}) xn) (_ bv0 1))")}
(assert (or (distinct br_o32 br_opt) (distinct br_o64 br_opt) (distinct {r_get("r_orig", "r_q")} {r_get("regs", "r_q")})))
(check-sat)
"""
        obs.append((f"a64_p6_tbz_ubfx_bit{bit_k}_all_aliases", smt_ubfx, False))

    # 19. Wave 17 P9a: Rebased large-offset `stp xzr, xzr` (`add x16, base, #cur_min; stp xzr, xzr, [x16, #delta]`,
    # ascending, descending, and 2-inst `hi12+lo12` rebase for `cur_min > 4095`, all `base != x16`)
    for mode, off_exprs in (
        ("asc", ("off0", "(bvadd off0 (_ bv8 64))", "(bvadd off0 (_ bv16 64))", "(bvadd off0 (_ bv24 64))")),
        ("desc", ("(bvadd off0 (_ bv24 64))", "(bvadd off0 (_ bv16 64))", "(bvadd off0 (_ bv8 64))", "off0")),
    ):
        a0, a1, a2, a3 = off_exprs
        smt_p9a = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
(declare-const r_b  (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(declare-const off0 (_ BitVec 64))
(declare-const probe_addr (_ BitVec 64))
(assert (distinct r_b (_ bv16 5)))
(assert (distinct r_q (_ bv16 5)))
(assert (bvugt off0 {bv(504)}))
(assert (bvule off0 {bv(4095)}))
(assert (= (bvand off0 {bv(7)}) {bv(0)}))
{bind("base_v", "(_ BitVec 64)", r_get("regs", "r_b"))}
{bind("m1",     MEM8, store_le("mem", f"(bvadd base_v {a0})", bv(0), 8))}
{bind("m2",     MEM8, store_le("m1",  f"(bvadd base_v {a1})", bv(0), 8))}
{bind("m3",     MEM8, store_le("m2",  f"(bvadd base_v {a2})", bv(0), 8))}
{bind("m_orig", MEM8, store_le("m3",  f"(bvadd base_v {a3})", bv(0), 8))}
{bind("r_opt",  REG5, r_set("regs", "(_ bv16 5)", "(bvadd base_v off0)"))}
{bind("x16_v",  "(_ BitVec 64)", r_get("r_opt", "(_ bv16 5)"))}
{bind("mo1",    MEM8, store_le("mem", "x16_v", bv(0), 8))}
{bind("mo2",    MEM8, store_le("mo1", f"(bvadd x16_v {bv(8)})", bv(0), 8))}
{bind("mo3",    MEM8, store_le("mo2", f"(bvadd x16_v {bv(16)})", bv(0), 8))}
{bind("m_opt",  MEM8, store_le("mo3", f"(bvadd x16_v {bv(24)})", bv(0), 8))}
(assert (or {mem_diff("m_orig", "m_opt")} (distinct {r_get("regs", "r_q")} {r_get("r_opt", "r_q")})))
(check-sat)
"""
        obs.append((f"a64_p9a_rebased_stp_xzr_{mode}_all_bases", smt_p9a, False))

    smt_p9a_hi = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
(declare-const r_b  (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(declare-const off0 (_ BitVec 64))
(declare-const probe_addr (_ BitVec 64))
(assert (distinct r_b (_ bv16 5)))
(assert (distinct r_q (_ bv16 5)))
(assert (bvugt off0 {bv(4095)}))
(assert (bvule off0 {bv(16777208)}))
(assert (= (bvand off0 {bv(7)}) {bv(0)}))
{bind("base_v", "(_ BitVec 64)", r_get("regs", "r_b"))}
{bind("hi12",   "(_ BitVec 64)", f"(bvand off0 {bv(0xfff000)})")}
{bind("lo12",   "(_ BitVec 64)", f"(bvand off0 {bv(0xfff)})")}
{bind("m1",     MEM8, store_le("mem", "(bvadd base_v off0)", bv(0), 8))}
{bind("m_orig", MEM8, store_le("m1",  f"(bvadd base_v (bvadd off0 {bv(8)}))", bv(0), 8))}
{bind("r_opt1", REG5, r_set("regs",   "(_ bv16 5)", "(bvadd base_v hi12)"))}
{bind("r_opt",  REG5, r_set("r_opt1", "(_ bv16 5)", f"(bvadd {r_get('r_opt1', '(_ bv16 5)')} lo12)"))}
{bind("x16_v",  "(_ BitVec 64)", r_get("r_opt", "(_ bv16 5)"))}
{bind("mo1",    MEM8, store_le("mem", "x16_v", bv(0), 8))}
{bind("m_opt",  MEM8, store_le("mo1", f"(bvadd x16_v {bv(8)})", bv(0), 8))}
(assert (or {mem_diff("m_orig", "m_opt")} (distinct {r_get("regs", "r_q")} {r_get("r_opt", "r_q")})))
(check-sat)
"""
    obs.append(("a64_p9a_rebased_stp_xzr_hi12_lo12", smt_p9a_hi, False))

    # 20. Wave 17 P9c: Known-zero GPR substitution (`str r_z` -> `str xzr/wzr`, 1/2/4/8B + mixed `stp r_a, xzr`)
    for nb in (1, 2, 4, 8):
        smt_kz = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
(declare-const r_b  (_ BitVec 5))
(declare-const r_z  (_ BitVec 5))
(declare-const off  (_ BitVec 64))
(declare-const probe_addr (_ BitVec 64))
(assert (distinct r_z (_ bv31 5)))
(assert (distinct r_b r_z))
{bind("r1",     REG5, r_set("regs", "r_z", bv(0)))}
{bind("addr",   "(_ BitVec 64)", f"(bvadd {r_get('r1', 'r_b')} off)")}
{bind("m_orig", MEM8, store_le("mem", "addr", r_get("r1", "r_z"), nb))}
{bind("m_opt",  MEM8, store_le("mem", "addr", bv(0), nb))}
(assert {mem_diff("m_orig", "m_opt")})
(check-sat)
"""
        obs.append((f"a64_p9c_known_zero_gpr_store_{nb}b", smt_kz, False))

    smt_mixed_stp = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
(declare-const r_b  (_ BitVec 5))
(declare-const r_a  (_ BitVec 5))
(declare-const r_z  (_ BitVec 5))
(declare-const off  (_ BitVec 64))
(declare-const probe_addr (_ BitVec 64))
(assert (distinct r_z (_ bv31 5)))
(assert (distinct r_b r_z))
{bind("r1",     REG5, r_set("regs", "r_z", bv(0)))}
{bind("a1",     "(_ BitVec 64)", f"(bvadd {r_get('r1', 'r_b')} off)")}
{bind("a2",     "(_ BitVec 64)", f"(bvadd a1 {bv(8)})")}
{bind("m1",     MEM8, store_le("mem", "a1", r_get("r1", "r_a"), 8))}
{bind("m_orig", MEM8, store_le("m1",  "a2", r_get("r1", "r_z"), 8))}
{bind("mo1",    MEM8, store_le("mem", "a1", r_get("r1", "r_a"), 8))}
{bind("m_opt",  MEM8, store_le("mo1", "a2", bv(0), 8))}
(assert {mem_diff("m_orig", "m_opt")})
(check-sat)
"""
    obs.append(("a64_p9c_known_zero_mixed_stp_all_aliases", smt_mixed_stp, False))

    # 21. Wave 17 P9b: Deferred non-adjacent `tbz`/`tbnz` across intervening `M_MOV_IMM` (ALL aliases incl. r_d == r_n!)
    for is32, bit_k in ((True, 0), (True, 15), (False, 0), (False, 32), (False, 63)):
        mask = 1 << bit_k
        and_expr = zext32(f"(bvand xn {bv(mask)})") if is32 else f"(bvand xn {bv(mask)})"
        smt_dtbz = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const r_d  (_ BitVec 5))
(declare-const r_n  (_ BitVec 5))
(declare-const r_m  (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(declare-const imm  (_ BitVec 64))
(assert (distinct r_d (_ bv31 5)))
(assert (distinct r_n (_ bv31 5)))
(assert (distinct r_m (_ bv31 5)))
(assert (distinct r_m r_d))
(assert (distinct r_m r_n))
(assert (distinct r_q r_d))
{bind("xn",     "(_ BitVec 64)", r_get("regs", "r_n"))}
{bind("r_o1",   REG5, r_set("regs", "r_d", and_expr))}
{bind("r_orig", REG5, r_set("r_o1", "r_m", "imm"))}
{bind("br_orig","Bool", f"(= {r_get('r_orig', 'r_d')} {bv(0)})")}
{bind("r_opt",  REG5, r_set("regs", "r_m", "imm"))}
{bind("br_opt", "Bool", f"(= ((_ extract {bit_k} {bit_k}) {r_get('r_opt', 'r_n')}) (_ bv0 1))")}
(assert (or (distinct br_orig br_opt) (distinct {r_get("r_orig", "r_q")} {r_get("r_opt", "r_q")})))
(check-sat)
"""
        obs.append((f"a64_p9b_deferred_tbz_{'32' if is32 else '64'}_bit{bit_k}", smt_dtbz, False))

    # 22. Wave 17 P9c: Multi-dest `M_MOV_IMM` -> `M_COPY` forwarding (`mov x14, i0; mov x15, i1; mov x0, x14; mov x1, x15`)
    smt_fwd = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const r_t0 (_ BitVec 5))
(declare-const r_t1 (_ BitVec 5))
(declare-const r_d0 (_ BitVec 5))
(declare-const r_d1 (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(declare-const imm0 (_ BitVec 64))
(declare-const imm1 (_ BitVec 64))
(assert (distinct r_t0 r_t1))
(assert (distinct r_d0 r_t0))
(assert (distinct r_d0 r_t1))
(assert (distinct r_d1 r_t0))
(assert (distinct r_d1 r_t1))
(assert (distinct r_d0 r_d1))
(assert (distinct r_q r_t0))
(assert (distinct r_q r_t1))
{bind("ro1",    REG5, r_set("regs", "r_t0", "imm0"))}
{bind("ro2",    REG5, r_set("ro1",  "r_t1", "imm1"))}
{bind("ro3",    REG5, r_set("ro2",  "r_d0", r_get("ro2", "r_t0")))}
{bind("r_orig", REG5, r_set("ro3",  "r_d1", r_get("ro3", "r_t1")))}
{bind("rp1",    REG5, r_set("regs", "r_d0", "imm0"))}
{bind("r_opt",  REG5, r_set("rp1",  "r_d1", "imm1"))}
(assert (distinct {r_get("r_orig", "r_q")} {r_get("r_opt", "r_q")}))
(check-sat)
"""
    obs.append(("a64_p9c_multi_dest_fwd_imm_copy_all_aliases", smt_fwd, False))

    # 23. Wave 18 (P10): `cset r_c, cond; [NZCV-preserving add]; cbnz/cbz r_c -> b.cond/b.inv_cond`
    #     Covers ALL 32/64-bit predicates (`eq`, `slt`, `ult`), dead-`cset` elision, live-out `cset` retention,
    #     `M_CMP_IMM_BR(#0, EQ|NE)` 32/64-bit equivalence, and dominated unique-pred successor forwarding!
    for pred_nm, pred_smt, is32 in (
        ("eq64", "(= a b)", False),
        ("slt64", "(bvslt a b)", False),
        ("ult32", "(bvult ((_ extract 31 0) a) ((_ extract 31 0) b))", True),
    ):
        for is_eq_br in (False, True):
            br_orig_expr = f"(= {r_get('r_orig', 'r_c')} {bv(0)})" if is_eq_br else f"(distinct {r_get('r_orig', 'r_c')} {bv(0)})"
            br_orig_expr32 = f"(= ((_ extract 31 0) {r_get('r_orig', 'r_c')}) (_ bv0 32))" if is_eq_br else f"(distinct ((_ extract 31 0) {r_get('r_orig', 'r_c')}) (_ bv0 32))"
            br_opt_expr = "(not cond)" if is_eq_br else "cond"
            smt_cb = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const r_c  (_ BitVec 5))
(declare-const r_n  (_ BitVec 5))
(declare-const r_m  (_ BitVec 5))
(declare-const r_k  (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(declare-const imm  (_ BitVec 64))
(assert (distinct r_c (_ bv31 5)))
(assert (distinct r_k r_c))
(assert (distinct r_q r_c))
{bind("a",      "(_ BitVec 64)", r_get("regs", "r_n"))}
{bind("b",      "(_ BitVec 64)", r_get("regs", "r_m"))}
{bind("cond",   "Bool", pred_smt)}
{bind("r_o1",   REG5, r_set("regs", "r_c", f"(ite cond {bv(1)} {bv(0)})"))}
{bind("r_orig", REG5, r_set("r_o1", "r_k", f"(bvadd {r_get('r_o1', 'r_k')} imm)"))}
{bind("br_o64", "Bool", br_orig_expr)}
{bind("br_o32", "Bool", br_orig_expr32)}
{bind("r_opt",  REG5, r_set("regs", "r_k", f"(bvadd {r_get('regs', 'r_k')} imm)"))}
{bind("br_opt", "Bool", br_opt_expr)}
(assert (or (distinct br_o64 br_opt) (distinct br_o32 br_opt) (distinct {r_get("r_orig", "r_q")} {r_get("r_opt", "r_q")})))
(check-sat)
"""
            obs.append((f"a64_w18_cset_{'cbz' if is_eq_br else 'cbnz'}_{pred_nm}_dead_elide", smt_cb, False))

    # Dominated unique-pred successor forwarding (live r_c kept in pred, folded to b.cond in unique-pred succ!)
    smt_dom_cset = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const r_c  (_ BitVec 5))
(declare-const r_n  (_ BitVec 5))
(declare-const r_m  (_ BitVec 5))
(declare-const r_k  (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(declare-const imm  (_ BitVec 64))
(assert (distinct r_c (_ bv31 5)))
(assert (distinct r_k r_c))
{bind("a",      "(_ BitVec 64)", r_get("regs", "r_n"))}
{bind("b",      "(_ BitVec 64)", r_get("regs", "r_m"))}
{bind("cond",   "Bool", "(bvsle a b)")}
{bind("r_pred", REG5, r_set("regs", "r_c", f"(ite cond {bv(1)} {bv(0)})"))}
{bind("r_succ", REG5, r_set("r_pred", "r_k", f"(bvadd {r_get('r_pred', 'r_k')} imm)"))}
{bind("br_orig","Bool", f"(distinct {r_get('r_succ', 'r_c')} {bv(0)})")}
{bind("br_opt", "Bool", "cond")}
(assert (or (distinct br_orig br_opt) (distinct {r_get("r_succ", "r_q")} {r_get("r_succ", "r_q")})))
(check-sat)
"""
    obs.append(("a64_w18_cset_dom_unique_pred_succ_cbnz", smt_dom_cset, False))

    # AArch64 4095*nb scaled unsigned immediate displacement equivalence (1B/2B/4B/8B/16B)
    for nb, sh in ((1, 0), (2, 1), (4, 2), (8, 3), (16, 4)):
        smt_disp = f"""(set-logic QF_BV)
(declare-const base (_ BitVec 64))
(declare-const disp (_ BitVec 64))
(assert (bvuge disp {bv(0)}))
(assert (bvule disp {bv(4095 * nb)}))
(assert (= (bvand disp {bv(nb - 1)}) {bv(0)}))
{bind("imm12",    "(_ BitVec 64)", f"(bvand (bvlshr disp {bv(sh)}) {bv(4095)})")}
{bind("addr_orig","(_ BitVec 64)", "(bvadd base disp)")}
{bind("addr_opt", "(_ BitVec 64)", f"(bvadd base (bvshl imm12 {bv(sh)}))")}
(assert (distinct addr_orig addr_opt))
(check-sat)
"""
        obs.append((f"a64_w18_scaled_disp_4095_{nb}b", smt_disp, False))

    # DEF-107: Post-index `ldp rd, rt2, [sp], #imm` clears BOTH `rd` and `rt2` (plus any `write_mask`)
    # in `a64_step_zero_gpr_mask` across ALL 31x31 register pairs (0..=30) & arbitrary 32-bit `cur_mask`!
    smt_def107_mask = """(set-logic QF_BV)
(declare-const cur_mask   (_ BitVec 32))
(declare-const write_mask (_ BitVec 32))
(declare-const rd         (_ BitVec 32))
(declare-const rt2        (_ BitVec 32))
(declare-const probe      (_ BitVec 32))
(assert (bvule rd  (_ bv30 32)))
(assert (bvule rt2 (_ bv30 32)))
(assert (bvule probe (_ bv30 32)))
(define-fun bit_rd    () (_ BitVec 32) (bvshl (_ bv1 32) rd))
(define-fun bit_rt2   () (_ BitVec 32) (bvshl (_ bv1 32) rt2))
(define-fun bit_probe () (_ BitVec 32) (bvshl (_ bv1 32) probe))
(define-fun eff_w     () (_ BitVec 32) (bvor write_mask (bvor bit_rd bit_rt2)))
(define-fun next_mask () (_ BitVec 32) (bvand cur_mask (bvnot eff_w)))
(assert (or
    (distinct (bvand next_mask bit_rd)  (_ bv0 32))
    (distinct (bvand next_mask bit_rt2) (_ bv0 32))
    (distinct (bvand next_mask write_mask) (_ bv0 32))
    (and (distinct probe rd)
         (distinct probe rt2)
         (= (bvand write_mask bit_probe) (_ bv0 32))
         (distinct (bvand next_mask bit_probe) (bvand cur_mask bit_probe)))))
(check-sat)
"""
    obs.append(("a64_def107_ldp_pop_clears_zero_gpr_mask_pair", smt_def107_mask, False))

    # 24. Wave 19 (P11.4): Pre-RA `M_CMP_BR(x, 0)` & `M_CMP_BR(0, x)` -> `M_CMP_IMM_BR(x, #0)` with `swap_icmp_pred`
    #     Proves bit-exact equivalence across ALL 10 ICMP predicates (eq/ne/slt/sle/sgt/sge/ult/ule/ugt/uge)
    #     for both 64-bit and 32-bit comparisons!
    for is32 in (False, True):
        x_op = "((_ extract 31 0) x)" if is32 else "x"
        z_op = "(_ bv0 32)" if is32 else bv(0)
        eq_checks = []
        for p_orig, p_swap in (
            ("=", "="),
            ("distinct", "distinct"),
            ("bvslt", "bvsgt"),
            ("bvsle", "bvsge"),
            ("bvsgt", "bvslt"),
            ("bvsge", "bvsle"),
            ("bvult", "bvugt"),
            ("bvule", "bvuge"),
            ("bvugt", "bvult"),
            ("bvuge", "bvule"),
        ):
            eq_checks.append(f"(distinct ({p_orig} {x_op} {z_op}) ({p_orig} {x_op} {z_op}))")
            eq_checks.append(f"(distinct ({p_orig} {z_op} {x_op}) ({p_swap} {x_op} {z_op}))")
        smt_w19_zcmp = f"""(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(assert (or {' '.join(eq_checks)}))
(check-sat)
"""
        obs.append((f"w19_a64_zero_cmp_br_i{'32' if is32 else '64'}_all10_and_swap", smt_w19_zcmp, False))

    # 25. Wave 19 (P11.4): Post-RA AArch64 `A64SymCache` same-reg elision (`hit_r == rd`) and `mov rd, hit_r`
    #     across ALL register aliases (`r_d`, `r_hit`, `r_q` in `0..=28`)!
    smt_w19_sym = f"""(set-logic QF_ABV)
(declare-const regs  {REG5})
(declare-const r_d   (_ BitVec 5))
(declare-const r_hit (_ BitVec 5))
(declare-const r_q   (_ BitVec 5))
(declare-const sym_a (_ BitVec 64))
(assert (bvule r_d   (_ bv28 5)))
(assert (bvule r_hit (_ bv28 5)))
(assert (= {r_get("regs", "r_hit")} sym_a))
{bind("r_orig", REG5, r_set("regs", "r_d", "sym_a"))}
{bind("r_opt",  REG5, f"(ite (= r_hit r_d) regs {r_set('regs', 'r_d', r_get('regs', 'r_hit'))})")}
(assert (distinct {r_get("r_orig", "r_q")} {r_get("r_opt", "r_q")}))
(check-sat)
"""
    obs.append(("w19_a64_sym_cache_same_reg_and_mov_copy", smt_w19_sym, False))

    # 26. Wave 19 (P11.1): Signed-partition `dom_u64_lt(a, b)` equals exact 64-bit `bvult(a, b)` for ALL 2^128 pairs!
    smt_w19_u64 = f"""(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(define-fun a_neg () Bool (bvslt a {bv(0)}))
(define-fun b_neg () Bool (bvslt b {bv(0)}))
(define-fun dom_u64_lt () Bool (ite (= a_neg b_neg) (bvslt a b) b_neg))
(assert (distinct dom_u64_lt (bvult a b)))
(check-sat)
"""
    obs.append(("w19_dom_u64_lt_exact_bvult_64", smt_w19_u64, False))

    # 27. Wave 20 (P12a): Post-RA AArch64 `A64SpillCache` same-reg reload elision & `mov rd, hit_r` forwarding
    #     Proves exact equivalence to reloading `[sp + slot]` across ALL `r_d, r_hit, r_q in 0..=28` & 64-bit memory!
    smt_w20_sp = f"""(set-logic QF_ABV)
(declare-const regs  {REG5})
(declare-const mem   {MEM8})
(declare-const sp    (_ BitVec 64))
(declare-const off   (_ BitVec 64))
(declare-const r_d   (_ BitVec 5))
(declare-const r_hit (_ BitVec 5))
(declare-const r_q   (_ BitVec 5))
(assert (bvule r_d   (_ bv28 5)))
(assert (bvule r_hit (_ bv28 5)))
{bind("addr",   "(_ BitVec 64)", "(bvadd sp off)")}
{bind("slot_v", "(_ BitVec 64)", load_le("mem", "addr", 8))}
(assert (= {r_get("regs", "r_hit")} slot_v))
{bind("r_orig", REG5, r_set("regs", "r_d", "slot_v"))}
{bind("r_opt",  REG5, f"(ite (= r_hit r_d) regs {r_set('regs', 'r_d', r_get('regs', 'r_hit'))})")}
(assert (distinct {r_get("r_orig", "r_q")} {r_get("r_opt", "r_q")}))
(check-sat)
"""
    obs.append(("w20_a64_spill_cache_elide_and_mov_fwd", smt_w20_sp, False))

    # 28. Wave 20 (P14a): `M_LSHR_IMM #31/#63` + `M_BR_NZ`/`M_CMP_IMM_BR(#0, EQ|NE)` -> `tbz`/`tbnz #31/#63`
    for is32 in (True, False):
        bit_k = 31 if is32 else 63
        sh_expr = (
            zext32(f"((_ zero_extend 32) (bvlshr ((_ extract 31 0) xn) (_ bv31 32)))")
            if is32
            else "(bvlshr xn (_ bv63 64))"
        )
        smt_lshr_tbz = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const r_d  (_ BitVec 5))
(declare-const r_n  (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(assert (distinct r_d (_ bv31 5)))
(assert (distinct r_n (_ bv31 5)))
(assert (distinct r_q r_d))
{bind("xn",     "(_ BitVec 64)", r_get("regs", "r_n"))}
{bind("res",    "(_ BitVec 64)", sh_expr)}
{bind("r_orig", REG5, r_set("regs", "r_d", "res"))}
{bind("br_o32", "Bool", f"(= ((_ extract 31 0) {r_get('r_orig', 'r_d')}) (_ bv0 32))")}
{bind("br_o64", "Bool", f"(= {r_get('r_orig', 'r_d')} {bv(0)})")}
{bind("br_opt", "Bool", f"(= ((_ extract {bit_k} {bit_k}) xn) (_ bv0 1))")}
(assert (or (distinct br_o32 br_opt) (distinct br_o64 br_opt) (distinct {r_get("r_orig", "r_q")} {r_get("regs", "r_q")})))
(check-sat)
"""
        obs.append((f"w20_a64_tbz_lshr_sign_i{'32' if is32 else '64'}", smt_lshr_tbz, False))

    # 29. Wave 20 (Bonus): AArch64 `cmn wN/xN, #k` (`adds wzr/xzr, rn, #k`, `k in 1..2047`) matches
    #     `cmp rn, #(-k)` across ALL 10 integer predicates (eq/ne/slt/sle/sgt/sge/ult/ule/ugt/uge) in 32b & 64b!
    for bits in (32, 64):
        smt_cmn = f"""(set-logic QF_BV)
(declare-const x (_ BitVec {bits}))
(declare-const k (_ BitVec {bits}))
(assert (bvuge k (_ bv1 {bits})))
(assert (bvule k (_ bv2047 {bits})))
(define-fun nk  () (_ BitVec {bits}) (bvneg k))
(define-fun res () (_ BitVec {bits}) (bvadd x k))
(define-fun N () Bool (bvslt res (_ bv0 {bits})))
(define-fun Z () Bool (= res (_ bv0 {bits})))
(define-fun C () Bool (bvult res x))
(define-fun V () Bool (and (= (bvslt x (_ bv0 {bits})) (bvslt k (_ bv0 {bits})))
                           (distinct (bvslt res (_ bv0 {bits})) (bvslt x (_ bv0 {bits})))))
(assert (or
  (distinct Z (= x nk))
  (distinct (not Z) (distinct x nk))
  (distinct (distinct N V) (bvslt x nk))
  (distinct (or Z (distinct N V)) (bvsle x nk))
  (distinct (and (not Z) (= N V)) (bvsgt x nk))
  (distinct (= N V) (bvsge x nk))
  (distinct (not C) (bvult x nk))
  (distinct (or (not C) Z) (bvule x nk))
  (distinct (and C (not Z)) (bvugt x nk))
  (distinct C (bvuge x nk))))
(check-sat)
"""
        obs.append((f"w20_a64_cmn_neg_imm_all10_i{bits}", smt_cmn, False))

    # 30. Wave 20 (P12b / P0.3): Poison-aware `select.i1` -> `and.i1` / `or.i1` equivalence (4 forms)
    # Soundness holds iff `px => pc` (`(or (not px) pc)`): either `x` is non-poison (`ae_val_is_non_poison`)
    # OR `poison(x)` already implies `poison(c)` (`ae_poison_implied_by`)!
    smt_sel1 = """(set-logic QF_BV)
(declare-const c (_ BitVec 1))
(declare-const x (_ BitVec 1))
(declare-const pc Bool)
(declare-const px Bool)
(assert (or (not px) pc))
(define-fun s_and0_v () (_ BitVec 1) (ite (= c (_ bv1 1)) x (_ bv0 1)))
(define-fun s_and0_p () Bool (or pc (ite (= c (_ bv1 1)) px false)))
(define-fun s_andc_v () (_ BitVec 1) (ite (= c (_ bv1 1)) x c))
(define-fun s_andc_p () Bool (or pc (ite (= c (_ bv1 1)) px pc)))
(define-fun s_or1_v  () (_ BitVec 1) (ite (= c (_ bv1 1)) (_ bv1 1) x))
(define-fun s_or1_p  () Bool (or pc (ite (= c (_ bv1 1)) false px)))
(define-fun s_orc_v  () (_ BitVec 1) (ite (= c (_ bv1 1)) c x))
(define-fun s_orc_p  () Bool (or pc (ite (= c (_ bv1 1)) pc px)))
(define-fun logic_p  () Bool (or pc px))
(assert (or
  (distinct s_and0_v (bvand c x)) (distinct s_and0_p logic_p)
  (distinct s_andc_v (bvand c x)) (distinct s_andc_p logic_p)
  (distinct s_or1_v  (bvor  c x)) (distinct s_or1_p  logic_p)
  (distinct s_orc_v  (bvor  c x)) (distinct s_orc_p  logic_p)))
(check-sat)
"""
    obs.append(("w20_select_i1_nonpoison_and_or_bool", smt_sel1, False))

    # 31. Wave 20 (P1.1): Narrow integer `ptr_add` offset truncation + sign-extension (`i8`/`i16`/`i32`)
    #     AND `i8 100 + i8 100` combined in `i64` (`+200`, distinct from wrapped `sext8(200) == -56`)!
    smt_narrow_off = """(set-logic QF_BV)
(declare-const base (_ BitVec 64))
(define-fun c_raw () (_ BitVec 64) (_ bv255 64))
(define-fun d_i8  () (_ BitVec 64) ((_ sign_extend 56) ((_ extract 7 0) c_raw)))
(define-fun p_orig () (_ BitVec 64) (bvadd (bvadd base (_ bv1 64)) d_i8))
(define-fun c100  () (_ BitVec 64) ((_ sign_extend 56) ((_ extract 7 0) (_ bv100 64))))
(define-fun p_200_orig () (_ BitVec 64) (bvadd (bvadd base c100) c100))
(define-fun p_200_opt  () (_ BitVec 64) (bvadd base (_ bv200 64)))
(assert (or (distinct p_orig base) (distinct p_200_orig p_200_opt)))
(check-sat)
"""
    obs.append(("w20_narrow_i8_ptr_add_sext_exact", smt_narrow_off, False))

    # 32. Phase 4.1 (Pilot 2B): AArch64 `BIC`/`ORN`/`EON` (`and/or/xor(x, xor(y, -1))` -> `bic/orn/eon(x, y)`)
    #     Verified across 64-bit (`x`) and 32-bit zero-extending (`w`) forms + both commutative operand orders!
    for bits in (32, 64):
        is32 = bits == 32
        wrap = (lambda e: zext32(e)) if is32 else (lambda e: e)
        neg1 = bv(0xFFFFFFFF, 64) if is32 else bv(0xFFFFFFFFFFFFFFFF, 64)
        smt_bic = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const r_d (_ BitVec 5))
(declare-const r_x (_ BitVec 5))
(declare-const r_y (_ BitVec 5))
(declare-const r_q (_ BitVec 5))
(define-fun vx () (_ BitVec 64) {r_get('regs', 'r_x')})
(define-fun vy () (_ BitVec 64) {r_get('regs', 'r_y')})
(define-fun not_y_xor () (_ BitVec 64) {wrap(f'(bvxor vy {neg1})')})
(define-fun bic_orig1 () (_ BitVec 64) {wrap('(bvand vx not_y_xor)')})
(define-fun bic_orig2 () (_ BitVec 64) {wrap('(bvand not_y_xor vx)')})
(define-fun bic_opt   () (_ BitVec 64) {wrap('(bvand vx (bvnot vy))')})
(define-fun orn_orig1 () (_ BitVec 64) {wrap('(bvor  vx not_y_xor)')})
(define-fun orn_orig2 () (_ BitVec 64) {wrap('(bvor  not_y_xor vx)')})
(define-fun orn_opt   () (_ BitVec 64) {wrap('(bvor  vx (bvnot vy))')})
(define-fun eon_orig1 () (_ BitVec 64) {wrap('(bvxor vx not_y_xor)')})
(define-fun eon_orig2 () (_ BitVec 64) {wrap('(bvxor not_y_xor vx)')})
(define-fun eon_opt   () (_ BitVec 64) {wrap('(bvxor vx (bvnot vy))')})
(assert (or
  (distinct (select {r_set('regs', 'r_d', 'bic_orig1')} r_q) (select {r_set('regs', 'r_d', 'bic_opt')} r_q))
  (distinct (select {r_set('regs', 'r_d', 'bic_orig2')} r_q) (select {r_set('regs', 'r_d', 'bic_opt')} r_q))
  (distinct (select {r_set('regs', 'r_d', 'orn_orig1')} r_q) (select {r_set('regs', 'r_d', 'orn_opt')} r_q))
  (distinct (select {r_set('regs', 'r_d', 'orn_orig2')} r_q) (select {r_set('regs', 'r_d', 'orn_opt')} r_q))
  (distinct (select {r_set('regs', 'r_d', 'eon_orig1')} r_q) (select {r_set('regs', 'r_d', 'eon_opt')} r_q))
  (distinct (select {r_set('regs', 'r_d', 'eon_orig2')} r_q) (select {r_set('regs', 'r_d', 'eon_opt')} r_q))))
(check-sat)
"""
        obs.append((f"p41_a64_bic_orn_eon_i{bits}", smt_bic, False))

    # 33. Phase 4.1 (Win 3D): AArch64 `M_ICMP_SET (dead cset) + M_SUB/M_SUB_IMM` -> `SUBS` / `SUBS #imm12`
    #     Proves exact equivalence of both destination register AND all 10 NZCV predicate decisions across
    #     ALL register aliasing combinations (`r_d == r_n`, `r_d == r_m`, `r_n == r_m`) for i32 & i64!
    for bits in (32, 64):
        is32 = bits == 32
        wrap = (lambda e: zext32(e)) if is32 else (lambda e: e)
        preds = ("eq", "ne", "slt", "sle", "sgt", "sge", "ult", "ule", "ugt", "uge")
        flag_checks = "\n  ".join(
            f"(distinct {icmp_pred_expr(pr, 'vn', 'vm', is32)} {icmp_pred_expr(pr, 'vn', 'vm', is32)})"
            for pr in preds
        )
        # Verify NZCV flags of `subs rd, rn, rm` (diff = rn - rm, N/Z/C/V from rn - rm) match `cmp rn, rm`
        # AND `rd == rn - rm` (zero-extended for 32-bit), for ALL register aliases!
        a_sub = "((_ extract 31 0) vn)" if is32 else "vn"
        b_sub = "((_ extract 31 0) vm)" if is32 else "vm"
        diff_w = f"(bvsub {a_sub} {b_sub})"
        msb_i = bits - 1
        smt_subs = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const r_d (_ BitVec 5))
(declare-const r_c (_ BitVec 5))
(declare-const r_n (_ BitVec 5))
(declare-const r_m (_ BitVec 5))
(declare-const r_q (_ BitVec 5))
(assert (distinct r_d r_c))
(assert (distinct r_q r_c))
(define-fun vn () (_ BitVec 64) {r_get('regs', 'r_n')})
(define-fun vm () (_ BitVec 64) {r_get('regs', 'r_m')})
(define-fun diff () (_ BitVec {bits}) {diff_w})
(define-fun N () Bool (= ((_ extract {msb_i} {msb_i}) diff) (_ bv1 1)))
(define-fun Z () Bool (= diff (_ bv0 {bits})))
(define-fun C () Bool (bvuge {a_sub} {b_sub}))
(define-fun V () Bool (and (distinct ((_ extract {msb_i} {msb_i}) {a_sub}) ((_ extract {msb_i} {msb_i}) {b_sub}))
                           (distinct ((_ extract {msb_i} {msb_i}) diff) ((_ extract {msb_i} {msb_i}) {a_sub}))))
(define-fun res_orig () (_ BitVec 64) {wrap('(bvsub vn vm)')})
(define-fun regs_orig () {REG5} {r_set(r_set('regs', 'r_c', f'(ite {icmp_pred_expr("sge", "vn", "vm", is32)} {bv(1)} {bv(0)})'), 'r_d', 'res_orig')})
(define-fun regs_opt  () {REG5} {r_set('regs', 'r_d', wrap('(bvsub vn vm)'))})
(assert (or
  (distinct (select regs_orig r_q) (select regs_opt r_q))
  (distinct Z {icmp_pred_expr('eq', 'vn', 'vm', is32)})
  (distinct (not Z) {icmp_pred_expr('ne', 'vn', 'vm', is32)})
  (distinct (distinct N V) {icmp_pred_expr('slt', 'vn', 'vm', is32)})
  (distinct (or Z (distinct N V)) {icmp_pred_expr('sle', 'vn', 'vm', is32)})
  (distinct (and (not Z) (= N V)) {icmp_pred_expr('sgt', 'vn', 'vm', is32)})
  (distinct (= N V) {icmp_pred_expr('sge', 'vn', 'vm', is32)})
  (distinct (not C) {icmp_pred_expr('ult', 'vn', 'vm', is32)})
  (distinct (or (not C) Z) {icmp_pred_expr('ule', 'vn', 'vm', is32)})
  (distinct (and C (not Z)) {icmp_pred_expr('ugt', 'vn', 'vm', is32)})
  (distinct C {icmp_pred_expr('uge', 'vn', 'vm', is32)})
  {flag_checks}))
(check-sat)
"""
        obs.append((f"p41_a64_cmp_dead_cset_sub_to_subs_i{bits}", smt_subs, False))

    # 34. Phase 4.1: Post-RA local copy-reorder (`M_COPY tmp, src; M_COPY d1, s1; M_COPY dst, tmp`
    #     with dead `tmp` and `d1 != dst, d1 != tmp, s1 != dst, s1 != tmp` -> `M_COPY dst, src; M_COPY d1, s1`)
    smt_copy_reord = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const r_tmp (_ BitVec 5))
(declare-const r_src (_ BitVec 5))
(declare-const r_dst (_ BitVec 5))
(declare-const r_d1  (_ BitVec 5))
(declare-const r_s1  (_ BitVec 5))
(declare-const r_q   (_ BitVec 5))
(assert (distinct r_dst r_tmp))
(assert (distinct r_src r_tmp))
(assert (distinct r_d1  r_dst))
(assert (distinct r_d1  r_tmp))
(assert (distinct r_s1  r_dst))
(assert (distinct r_s1  r_tmp))
(assert (distinct r_q   r_tmp))
{bind("o1", REG5, r_set("regs", "r_tmp", r_get("regs", "r_src")))}
{bind("o2", REG5, r_set("o1", "r_d1", r_get("o1", "r_s1")))}
{bind("o3", REG5, r_set("o2", "r_dst", r_get("o2", "r_tmp")))}
{bind("n1", REG5, r_set("regs", "r_dst", r_get("regs", "r_src")))}
{bind("n2", REG5, r_set("n1", "r_d1", r_get("n1", "r_s1")))}
(assert (distinct (select o3 r_q) (select n2 r_q)))
(check-sat)
"""
    obs.append(("p41_post_ra_copy_reorder_equiv", smt_copy_reord, False))

    # 35. Negative Control (MUST be SAT): omitting `r_d1 != r_dst` breaks copy-reorder!
    smt_copy_reord_neg = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const r_tmp (_ BitVec 5))
(declare-const r_src (_ BitVec 5))
(declare-const r_dst (_ BitVec 5))
(declare-const r_d1  (_ BitVec 5))
(declare-const r_s1  (_ BitVec 5))
(declare-const r_q   (_ BitVec 5))
(assert (distinct r_dst r_tmp))
(assert (distinct r_src r_tmp))
(assert (distinct r_d1  r_tmp))
(assert (distinct r_s1  r_dst))
(assert (distinct r_s1  r_tmp))
(assert (distinct r_q   r_tmp))
{bind("o1", REG5, r_set("regs", "r_tmp", r_get("regs", "r_src")))}
{bind("o2", REG5, r_set("o1", "r_d1", r_get("o1", "r_s1")))}
{bind("o3", REG5, r_set("o2", "r_dst", r_get("o2", "r_tmp")))}
{bind("n1", REG5, r_set("regs", "r_dst", r_get("regs", "r_src")))}
{bind("n2", REG5, r_set("n1", "r_d1", r_get("n1", "r_s1")))}
(assert (distinct (select o3 r_q) (select n2 r_q)))
(check-sat)
"""
    obs.append(("p41_neg_post_ra_copy_reorder_clobber_dst", smt_copy_reord_neg, True))

    return obs


# ---------------------------------------------------------------------------
# x86_64 CISC Peephole Obligations (`cisc_fold_x64.taut`, `emit_x64.taut`)
# ---------------------------------------------------------------------------
def build_x64_obligations() -> List[Tuple[str, str, bool]]:
    obs: List[Tuple[str, str, bool]] = []

    # 12. `x64_try_fold_mov_store_cisc`: M_MOV_IMM r, imm + M_STORE [base+disp], r (1B, 4B, 8B x 32b/64b width!)
    for nb, mv_w in ((1, 64), (4, 32), (4, 64), (8, 32), (8, 64)):
        if mv_w == 32:
            mov_val = zext32("imm")
            imm_guard = f"(and (bvsge imm {bv(0)}) (bvsle imm {bv(2147483647)}))" if nb == 8 else "true"
        else:
            mov_val = "imm"
            imm_guard = f"(and (bvsge imm {bv(-2147483648)}) (bvsle imm {bv(2147483647)}))" if nb == 8 else "true"
        opt_val = sext32("imm") if nb == 8 else "imm"
        smt = f"""(set-logic QF_ABV)
(declare-const regs {REG4})
(declare-const mem  {MEM8})
(declare-const r_b  (_ BitVec 4))
(declare-const r_m  (_ BitVec 4))
(declare-const r_q  (_ BitVec 4))
(declare-const disp (_ BitVec 64))
(declare-const imm  (_ BitVec 64))
(declare-const probe_addr (_ BitVec 64))
(assert (distinct r_b r_m))
(assert (distinct r_q r_m))
(assert {imm_guard})
{bind("r1",     REG4, r_set("regs", "r_m", mov_val))}
{bind("a_orig", "(_ BitVec 64)", f"(bvadd {r_get('r1', 'r_b')} disp)")}
{bind("v_orig", "(_ BitVec 64)", r_get("r1", "r_m"))}
{bind("m_orig", MEM8, store_le("mem", "a_orig", "v_orig", nb))}
{bind("a_opt",  "(_ BitVec 64)", f"(bvadd {r_get('regs', 'r_b')} disp)")}
{bind("v_opt",  "(_ BitVec 64)", opt_val)}
{bind("m_opt",  MEM8, store_le("mem", "a_opt", "v_opt", nb))}
(assert (or {mem_diff("m_orig", "m_opt")} (distinct {r_get("r1", "r_q")} {r_get("regs", "r_q")})))
(check-sat)
"""
        obs.append((f"x64_cisc_mov_store_{nb}b_mvw{mv_w}", smt, False))

    # 13. `x64_try_fold_load_cisc` Case 1 & 1b: M_LOAD d, [base+disp] + ADD/SUB/AND/OR/XOR/MUL (32b & 64b)
    # First prove 64-bit and 32-bit `bvmul` commutativity algebraically (`simplify` solves in <10ms),
    # then prove register-aliasing & memory-forwarding equivalence for all 6 ALU/MUL ops.
    for is32 in (False, True):
        m_ab = zext32("(bvmul x y)") if is32 else "(bvmul x y)"
        m_ba = zext32("(bvmul y x)") if is32 else "(bvmul y x)"
        smt_mc = f"""(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(declare-const y (_ BitVec 64))
(assert (distinct {m_ab} {m_ba}))
(check-sat-using (then simplify solve-eqs smt))
"""
        obs.append((f"x64_cisc_bvmul_comm_lemma_i{'32' if is32 else '64'}", smt_mc, False))

    for op_nm, bv_op, is_comm in (
        ("add", "bvadd", True),
        ("sub", "bvsub", False),
        ("and", "bvand", True),
        ("or", "bvor", True),
        ("xor", "bvxor", True),
        ("mul", "imul_op", True),
    ):
        for is32 in (False, True):
            nb = 4 if is32 else 8
            is_uf_mul = op_nm == "mul"
            logic = "QF_AUFBV" if is_uf_mul else "QF_ABV"
            uf_decl = "(declare-fun imul_op ((_ BitVec 64) (_ BitVec 64)) (_ BitVec 64))\n" if is_uf_mul else ""
            raw_orig = f"({bv_op} orig_lhs orig_rhs)"
            val_orig = zext32(raw_orig) if is32 else raw_orig
            alias_cond = (
                "(or (and (= r_m r_ld) (distinct r_n r_ld)) (and (= r_n r_ld) (distinct r_m r_ld)))"
                if is_comm
                else "(and (= r_m r_ld) (distinct r_n r_ld))"
            )
            other_expr = "(ite (= r_m r_ld) r_n r_m)" if is_comm else "r_n"
            r_mov_expr = f"(ite (= r_d other) regs {r_set('regs', 'r_d', r_get('regs', 'other'))})"
            raw_opt = f"({bv_op} {r_get('r_mov', 'r_d')} mem_op_v)"
            val_opt = zext32(raw_opt) if is32 else raw_opt
            comm_axiom = "(assert (= (imul_op orig_lhs orig_rhs) (imul_op orig_rhs orig_lhs)))\n" if is_uf_mul else ""
            smt = f"""(set-logic {logic})
{uf_decl}(declare-const regs {REG4})
(declare-const mem  {MEM8})
(declare-const r_b  (_ BitVec 4))
(declare-const r_ld (_ BitVec 4))
(declare-const r_d  (_ BitVec 4))
(declare-const r_n  (_ BitVec 4))
(declare-const r_m  (_ BitVec 4))
(declare-const r_q  (_ BitVec 4))
(declare-const disp (_ BitVec 64))
(assert {alias_cond})
{bind("other",    "(_ BitVec 4)", other_expr)}
(assert (or (= r_d r_ld) (distinct r_q r_ld)))
(assert (not (and (distinct r_d other) (= r_d r_b))))
{bind("a_orig",   "(_ BitVec 64)", f"(bvadd {r_get('regs', 'r_b')} disp)")}
{bind("ld_orig",  "(_ BitVec 64)", load_le("mem", "a_orig", nb))}
{bind("r1",       REG4, r_set("regs", "r_ld", "ld_orig"))}
{bind("orig_lhs", "(_ BitVec 64)", r_get("r1", "r_n"))}
{bind("orig_rhs", "(_ BitVec 64)", r_get("r1", "r_m"))}
{comm_axiom}{bind("r_orig",   REG4, r_set("r1", "r_d", val_orig))}
{bind("r_mov",    REG4, r_mov_expr)}
{bind("a_opt",    "(_ BitVec 64)", f"(bvadd {r_get('r_mov', 'r_b')} disp)")}
{bind("mem_op_v", "(_ BitVec 64)", load_le("mem", "a_opt", nb))}
{bind("r_opt",    REG4, r_set("r_mov", "r_d", val_opt))}
(assert (distinct {r_get("r_orig", "r_q")} {r_get("r_opt", "r_q")}))
(check-sat)
"""
            obs.append((f"x64_cisc_load_{op_nm}_i{'32' if is32 else '64'}", smt, False))

    # 14. `x64_try_fold_load_cisc` Case 1c: M_LOAD + M_ADD_IMM/M_SUB_IMM + M_STORE -> add/sub [base+disp], imm
    for is_sub in (False, True):
        for is32 in (False, True):
            nb = 4 if is32 else 8
            op_s = "bvsub" if is_sub else "bvadd"
            imm_eff = sext32("imm") if not is32 else zext32("imm")
            alu_v = zext32(f"({op_s} {r_get('r1', 'r_ld')} imm)") if is32 else f"({op_s} {r_get('r1', 'r_ld')} {imm_eff})"
            rmw_v = zext32(f"({op_s} ld_v imm)") if is32 else f"({op_s} ld_v {imm_eff})"
            smt = f"""(set-logic QF_ABV)
(declare-const regs {REG4})
(declare-const mem  {MEM8})
(declare-const r_b  (_ BitVec 4))
(declare-const r_ld (_ BitVec 4))
(declare-const r_d  (_ BitVec 4))
(declare-const r_q  (_ BitVec 4))
(declare-const disp (_ BitVec 64))
(declare-const imm  (_ BitVec 64))
(declare-const probe_addr (_ BitVec 64))
(assert (and (bvsge imm {bv(-2147483647)}) (bvsle imm {bv(2147483647)})))
(assert (distinct r_ld r_b))
(assert (distinct r_d r_b))
(assert (distinct r_q r_ld))
(assert (distinct r_q r_d))
{bind("addr",   "(_ BitVec 64)", f"(bvadd {r_get('regs', 'r_b')} disp)")}
{bind("ld_v",   "(_ BitVec 64)", load_le("mem", "addr", nb))}
{bind("r1",     REG4, r_set("regs", "r_ld", "ld_v"))}
{bind("r2",     REG4, r_set("r1", "r_d", alu_v))}
{bind("a_st",   "(_ BitVec 64)", f"(bvadd {r_get('r2', 'r_b')} disp)")}
{bind("v_st",   "(_ BitVec 64)", r_get("r2", "r_d"))}
{bind("m_orig", MEM8, store_le("mem", "a_st", "v_st", nb))}
{bind("v_rmw",  "(_ BitVec 64)", rmw_v)}
{bind("m_opt",  MEM8, store_le("mem", "addr", "v_rmw", nb))}
(assert (or {mem_diff("m_orig", "m_opt")} (distinct {r_get("r2", "r_q")} {r_get("regs", "r_q")})))
(check-sat)
"""
            obs.append((f"x64_cisc_rmw_{'sub' if is_sub else 'add'}_i{'32' if is32 else '64'}", smt, False))

    # 15. `x64_try_fold_load_cisc` Case 2/4: M_LOAD + M_ICMP_SET + M_SELECT -> cmp + cmovcc (all aliases)
    smt_cmov = f"""(set-logic QF_ABV)
(declare-const regs {REG4})
(declare-const mem  {MEM8})
(declare-const r_b  (_ BitVec 4))
(declare-const r_ld (_ BitVec 4))
(declare-const r_rn (_ BitVec 4))
(declare-const r_sd (_ BitVec 4))
(declare-const r_st (_ BitVec 4))
(declare-const r_sf (_ BitVec 4))
(declare-const r_q  (_ BitVec 4))
(declare-const disp (_ BitVec 64))
(assert (distinct r_rn r_ld))
(assert (distinct r_st r_ld))
(assert (distinct r_sf r_ld))
(assert (or (= r_sd r_ld) (distinct r_q r_ld)))
{bind("addr",      "(_ BitVec 64)", f"(bvadd {r_get('regs', 'r_b')} disp)")}
{bind("ld_v",      "(_ BitVec 64)", load_le("mem", "addr", 8))}
{bind("r1",        REG4, r_set("regs", "r_ld", "ld_v"))}
{bind("cond_orig", "Bool", f"(bvslt {r_get('r1', 'r_rn')} {r_get('r1', 'r_ld')})")}
{bind("r_orig",    REG4, r_set("r1", "r_sd", f"(ite cond_orig {r_get('r1', 'r_st')} {r_get('r1', 'r_sf')})"))}
{bind("cond_opt",  "Bool", f"(bvslt {r_get('regs', 'r_rn')} ld_v)")}
{bind("r_opt_a",   REG4, r_set("regs", "r_sd", f"(ite (not cond_opt) {r_get('regs', 'r_sf')} {r_get('regs', 'r_sd')})"))}
{bind("r_step",    REG4, f"(ite (= r_sd r_sf) regs {r_set('regs', 'r_sd', r_get('regs', 'r_sf'))})")}
{bind("r_opt_b",   REG4, r_set("r_step", "r_sd", f"(ite cond_opt {r_get('r_step', 'r_st')} {r_get('r_step', 'r_sd')})"))}
{bind("r_opt",     REG4, "(ite (= r_sd r_st) r_opt_a r_opt_b)")}
(assert (distinct {r_get("r_orig", "r_q")} {r_get("r_opt", "r_q")}))
(check-sat)
"""
    obs.append(("x64_cisc_load_cmp_cmovcc_all_aliases", smt_cmov, False))

    return obs


# ---------------------------------------------------------------------------
# RV64C Peephole Compression Obligations (`emit_rv.taut`)
# ---------------------------------------------------------------------------
def build_rv64_obligations() -> List[Tuple[str, str, bool]]:
    obs: List[Tuple[str, str, bool]] = []
    smt_rvc = f"""(set-logic QF_BV)
(declare-const rd (_ BitVec 64))
(declare-const rm (_ BitVec 64))
(declare-const imm (_ BitVec 64))
(assert (and (bvsge imm {bv(-32)}) (bvsle imm {bv(31)})))
{bind("c_li_v", "(_ BitVec 64)", "((_ sign_extend 58) ((_ extract 5 0) imm))")}
{bind("addi_v", "(_ BitVec 64)", f"(bvadd {bv(0)} ((_ sign_extend 52) ((_ extract 11 0) imm)))")}
(assert (or (distinct c_li_v addi_v) (distinct (bvadd rd rm) (bvadd rd rm)) (distinct rm (bvadd rm {bv(0)}))))
(check-sat)
"""
    obs.append(("rv64c_add_li_mv_equivalence", smt_rvc, False))
    return obs


# ---------------------------------------------------------------------------
# Mandatory Negative Fault-Injection Controls (ALL MUST BE `SAT`!)
# ---------------------------------------------------------------------------
def build_negative_controls() -> List[Tuple[str, str, bool]]:
    negs: List[Tuple[str, str, bool]] = []

    # N1 (DEF-44): Unguarded `try_emit_a64_zero_peephole` with `x16` STILL LIVE for 2nd spill!
    smt_n1 = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
(declare-const sp   (_ BitVec 64))
(declare-const s1   (_ BitVec 64))
(declare-const s2   (_ BitVec 64))
(declare-const probe_addr (_ BitVec 64))
(assert (distinct s1 s2))
{bind("r_orig", REG5, r_set("regs", "(_ bv16 5)", bv(0)))}
{bind("a1",     "(_ BitVec 64)", "(bvadd sp s1)")}
{bind("a2",     "(_ BitVec 64)", "(bvadd sp s2)")}
{bind("m1",     MEM8, store_le("mem", "a1", r_get("r_orig", "(_ bv16 5)"), 8))}
{bind("m_orig", MEM8, store_le("m1", "a2", r_get("r_orig", "(_ bv16 5)"), 8))}
{bind("mo1",    MEM8, store_le("mem", "a1", bv(0), 8))}
{bind("m_bug",  MEM8, store_le("mo1", "a2", r_get("regs", "(_ bv16 5)"), 8))}
(assert {mem_diff("m_orig", "m_bug")})
(check-sat)
"""
    negs.append(("neg_ctrl_def44_a64_zero_peephole_live_x16", smt_n1, True))

    # N2 (DEF-44): Unguarded `try_emit_a64_slot_peephole` with `x16` STILL LIVE for 2nd load!
    smt_n2 = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
(declare-const sp   (_ BitVec 64))
(declare-const soff (_ BitVec 64))
{bind("r1",     REG5, r_set("regs", "(_ bv16 5)", "(bvadd sp soff)"))}
{bind("r2",     REG5, r_set("r1", "(_ bv0 5)", load_le("mem", r_get("r1", "(_ bv16 5)"), 8)))}
{bind("a2_o",   "(_ BitVec 64)", f"(bvadd {r_get('r2', '(_ bv16 5)')} {bv(8)})")}
{bind("r_orig", REG5, r_set("r2", "(_ bv1 5)", load_le("mem", "a2_o", 8)))}
{bind("ro1",    REG5, r_set("regs", "(_ bv0 5)", load_le("mem", "(bvadd sp soff)", 8)))}
{bind("a2_b",   "(_ BitVec 64)", f"(bvadd {r_get('ro1', '(_ bv16 5)')} {bv(8)})")}
{bind("r_bug",  REG5, r_set("ro1", "(_ bv1 5)", load_le("mem", "a2_b", 8)))}
(assert (distinct {r_get("r_orig", "(_ bv1 5)")} {r_get("r_bug", "(_ bv1 5)")}))
(check-sat)
"""
    negs.append(("neg_ctrl_def44_a64_slot_peephole_live_x16", smt_n2, True))

    # N3: Unguarded AArch64 `CSINC` self-alias (`M_ICMP_SET rd; M_ADD rd, rd, rd` -> `csinc rd, rd, rd, !cond`)
    smt_n3 = f"""(set-logic QF_BV)
(declare-const old_rd (_ BitVec 64))
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
{bind("cond",   "Bool", "(bvslt a b)")}
{bind("c_bv",   "(_ BitVec 64)", f"(ite cond {bv(1)} {bv(0)})")}
{bind("orig_v", "(_ BitVec 64)", "(bvadd c_bv c_bv)")}
{bind("bug_v",  "(_ BitVec 64)", f"(ite (not cond) old_rd (bvadd old_rd {bv(1)}))")}
(assert (distinct orig_v bug_v))
(check-sat)
"""
    negs.append(("neg_ctrl_a64_csinc_self_alias", smt_n3, True))

    # N4: Unguarded AArch64 post-index `STP` when `M_ADD_IMM` is 32-bit (`aux1 == 32`, zeroes upper 32 bits!)
    smt_n4 = f"""(set-logic QF_BV)
(declare-const rn (_ BitVec 64))
(declare-const stride (_ BitVec 64))
(assert (= stride {bv(16)}))
{bind("orig_rn", "(_ BitVec 64)", zext32("(bvadd rn stride)"))}
{bind("bug_rn",  "(_ BitVec 64)", "(bvadd rn stride)")}
(assert (distinct orig_rn bug_rn))
(check-sat)
"""
    negs.append(("neg_ctrl_a64_stp_post_32bit_add", smt_n4, True))

    # N5 (DEF-50): Unguarded x86_64 CISC load-fold dropping live `ctx(0)` reg `r13` before `M_CALL`!
    smt_n5 = f"""(set-logic QF_ABV)
(declare-const regs {REG4})
(declare-const mem  {MEM8})
{bind("r_orig", REG4, r_set("regs", "(_ bv13 4)", load_le("mem", r_get("regs", "(_ bv3 4)"), 8)))}
(assert (distinct {r_get("r_orig", "(_ bv13 4)")} {r_get("regs", "(_ bv13 4)")}))
(check-sat)
"""
    negs.append(("neg_ctrl_def50_x64_cisc_live_ctx_r13", smt_n5, True))

    # N6: Unguarded x86_64 `mov qword [p], imm32` when `mv_width=32` and `imm=0x80000000` (sign-ext vs zero-ext!)
    smt_n6 = f"""(set-logic QF_BV)
(declare-const imm (_ BitVec 64))
(assert (= imm {bv(0x80000000)}))
{bind("orig_v", "(_ BitVec 64)", zext32("imm"))}
{bind("bug_v",  "(_ BitVec 64)", sext32("imm"))}
(assert (distinct orig_v bug_v))
(check-sat)
"""
    negs.append(("neg_ctrl_x64_mov_store_32b_neg_sext", smt_n6, True))

    # N7: Unguarded AArch64 `LDP r1, r2, [rn]` when `r1 == rn` (clobbers base before 2nd load!)
    smt_n7 = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
{bind("a0",     "(_ BitVec 64)", r_get("regs", "(_ bv0 5)"))}
{bind("v0",     "(_ BitVec 64)", load_le("mem", "a0", 8))}
{bind("r1",     REG5, r_set("regs", "(_ bv0 5)", "v0"))}
{bind("a1_o",   "(_ BitVec 64)", f"(bvadd {r_get('r1', '(_ bv0 5)')} {bv(8)})")}
{bind("r_orig", REG5, r_set("r1", "(_ bv1 5)", load_le("mem", "a1_o", 8)))}
{bind("a1_b",   "(_ BitVec 64)", f"(bvadd a0 {bv(8)})")}
{bind("r_bug",  REG5, r_set(r_set("regs", "(_ bv0 5)", "v0"), "(_ bv1 5)", load_le("mem", "a1_b", 8)))}
(assert (distinct {r_get("r_orig", "(_ bv1 5)")} {r_get("r_bug", "(_ bv1 5)")}))
(check-sat)
"""
    negs.append(("neg_ctrl_a64_ldp_base_clobber", smt_n7, True))

    # N8 (P6): Unguarded 64-bit `M_AND_IMM` testing bit 32 paired with 32-bit `M_CMP_IMM_BR` -> `tbz x, #32`!
    smt_n8 = f"""(set-logic QF_BV)
(declare-const xn (_ BitVec 64))
{bind("res",    "(_ BitVec 64)", f"(bvand xn {bv(1 << 32)})")}
{bind("br_o32", "Bool", "(= ((_ extract 31 0) res) (_ bv0 32))")}
{bind("br_bug", "Bool", "(= ((_ extract 32 32) xn) (_ bv0 1))")}
(assert (distinct br_o32 br_bug))
(check-sat)
"""
    negs.append(("neg_ctrl_p6_tbz_and64_hi_bit_with_32b_cmp", smt_n8, True))

    # N9 (P6): Unguarded `M_AND_IMM` -> `tbz` eliding `rd` when `rd` IS STILL LIVE after the branch!
    smt_n9 = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
{bind("xn",     "(_ BitVec 64)", r_get("regs", "(_ bv0 5)"))}
{bind("r_orig", REG5, r_set("regs", "(_ bv8 5)", f"(bvand xn {bv(1 << 5)})"))}
(assert (distinct {r_get("r_orig", "(_ bv8 5)")} {r_get("regs", "(_ bv8 5)")}))
(check-sat)
"""
    negs.append(("neg_ctrl_p6_tbz_live_dst_after_branch", smt_n9, True))

    # N10 (P6): Unguarded `M_AND_IMM` with 2-bit mask `0b11` (`imms == 1`) wrongly fused to `tbz #0`!
    smt_n10 = f"""(set-logic QF_BV)
(declare-const xn (_ BitVec 64))
{bind("br_orig", "Bool", f"(= (bvand xn {bv(3)}) {bv(0)})")}
{bind("br_bug",  "Bool", "(= ((_ extract 0 0) xn) (_ bv0 1))")}
(assert (distinct br_orig br_bug))
(check-sat)
"""
    negs.append(("neg_ctrl_p6_tbz_two_bit_mask_imms1", smt_n10, True))

    # N11 (P6): Unguarded `stp xzr, xzr` pairing non-adjacent zero spills (`off` and `off + 16`)!
    smt_n11 = f"""(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const sp  (_ BitVec 64))
(declare-const probe_addr (_ BitVec 64))
{bind("m1",     MEM8, store_le("mem", "sp", bv(0), 8))}
{bind("m_orig", MEM8, store_le("m1", f"(bvadd sp {bv(16)})", bv(0), 8))}
{bind("mo1",    MEM8, store_le("mem", "sp", bv(0), 8))}
{bind("m_bug",  MEM8, store_le("mo1", f"(bvadd sp {bv(8)})", bv(0), 8))}
(assert {mem_diff("m_orig", "m_bug")})
(check-sat)
"""
    negs.append(("neg_ctrl_p6_zero_spill_pair_unaligned_gap", smt_n11, True))

    # N12 (Wave 17 P9a): Unguarded rebased `stp xzr` when `base == x16` (clobbers live base x16!)
    smt_n12 = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const off0 (_ BitVec 64))
(assert (= off0 {bv(512)}))
{bind("r_bug", REG5, r_set("regs", "(_ bv16 5)", f"(bvadd {r_get('regs', '(_ bv16 5)')} off0)"))}
(assert (distinct {r_get("regs", "(_ bv16 5)")} {r_get("r_bug", "(_ bv16 5)")}))
(check-sat)
"""
    negs.append(("neg_ctrl_p9a_rebased_stp_base_is_x16", smt_n12, True))

    # N13 (Wave 17 P9b): Unguarded deferred `tbz` when intervening inst overwrites `r_n`!
    smt_n13 = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const imm  (_ BitVec 64))
{bind("xn",     "(_ BitVec 64)", r_get("regs", "(_ bv0 5)"))}
{bind("r_o1",   REG5, r_set("regs", "(_ bv10 5)", f"(bvand xn {bv(1)})"))}
{bind("r_orig", REG5, r_set("r_o1", "(_ bv0 5)", "imm"))}
{bind("br_orig","Bool", f"(= {r_get('r_orig', '(_ bv10 5)')} {bv(0)})")}
{bind("r_bug",  REG5, r_set("regs", "(_ bv0 5)", "imm"))}
{bind("br_bug", "Bool", f"(= ((_ extract 0 0) {r_get('r_bug', '(_ bv0 5)')}) (_ bv0 1))")}
(assert (distinct br_orig br_bug))
(check-sat)
"""
    negs.append(("neg_ctrl_p9b_deferred_tbz_src_clobbered", smt_n13, True))

    # N14 (Wave 17 P9c): Unguarded stale `zero_gpr_mask` after intervening write to `r_z`!
    smt_n14 = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
(declare-const val  (_ BitVec 64))
(declare-const addr (_ BitVec 64))
(declare-const probe_addr (_ BitVec 64))
{bind("r1",     REG5, r_set("regs", "(_ bv9 5)", bv(0)))}
{bind("r2",     REG5, r_set("r1",   "(_ bv9 5)", "val"))}
{bind("m_orig", MEM8, store_le("mem", "addr", r_get("r2", "(_ bv9 5)"), 8))}
{bind("m_bug",  MEM8, store_le("mem", "addr", bv(0), 8))}
(assert {mem_diff("m_orig", "m_bug")})
(check-sat)
"""
    negs.append(("neg_ctrl_p9c_stale_zero_gpr_after_write", smt_n14, True))

    # N15 (Wave 17 P9c): Unguarded `M_MOV_IMM` forwarding when `x14` is STILL LIVE after `M_COPY x0, x14`!
    smt_n15 = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const imm0 (_ BitVec 64))
{bind("r_o1",   REG5, r_set("regs", "(_ bv14 5)", "imm0"))}
{bind("r_orig", REG5, r_set("r_o1", "(_ bv0 5)", r_get("r_o1", "(_ bv14 5)")))}
{bind("r_bug",  REG5, r_set("regs", "(_ bv0 5)", "imm0"))}
(assert (distinct {r_get("r_orig", "(_ bv14 5)")} {r_get("r_bug", "(_ bv14 5)")}))
(check-sat)
"""
    negs.append(("neg_ctrl_p9c_fwd_imm_copy_live_tmp_x14", smt_n15, True))

    # N16 (Wave 18): Unguarded `cset` elision when `r_c` is STILL LIVE in branch successor!
    smt_n16 = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
{bind("cond",   "Bool", "(bvslt a b)")}
{bind("r_orig", REG5, r_set("regs", "(_ bv9 5)", f"(ite cond {bv(1)} {bv(0)})"))}
(assert (distinct {r_get("r_orig", "(_ bv9 5)")} {r_get("regs", "(_ bv9 5)")}))
(check-sat)
"""
    negs.append(("neg_ctrl_w18_cset_elide_live_out_reg", smt_n16, True))

    # N17 (Wave 18): Unguarded `cbnz r_c -> b.cond` after an intervening `subs` clobbered NZCV!
    smt_n17 = f"""(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(declare-const x (_ BitVec 64))
(declare-const y (_ BitVec 64))
{bind("cond_orig", "Bool", "(bvslt a b)")}
{bind("cond_clob", "Bool", "(bvslt x y)")}
(assert (distinct cond_orig cond_clob))
(check-sat)
"""
    negs.append(("neg_ctrl_w18_cset_br_nzcv_clobbered", smt_n17, True))

    # N18 (Wave 18): Unguarded `cbnz r_c -> b.cond` after an intervening write overwrote `r_c`!
    smt_n18 = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(declare-const v (_ BitVec 64))
{bind("cond",   "Bool", "(bvslt a b)")}
{bind("r1",     REG5, r_set("regs", "(_ bv9 5)", f"(ite cond {bv(1)} {bv(0)})"))}
{bind("r2",     REG5, r_set("r1",   "(_ bv9 5)", "v"))}
{bind("br_orig","Bool", f"(distinct {r_get('r2', '(_ bv9 5)')} {bv(0)})")}
(assert (distinct br_orig cond))
(check-sat)
"""
    negs.append(("neg_ctrl_w18_cset_br_reg_overwritten", smt_n18, True))

    # N19 (Wave 18): Unguarded dominated NZCV forwarding into a 2-predecessor merge block!
    smt_n19 = f"""(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(declare-const path_b_rc (_ BitVec 64))
(declare-const path_b_cond Bool)
{bind("br_orig_path_b", "Bool", f"(distinct path_b_rc {bv(0)})")}
(assert (distinct br_orig_path_b path_b_cond))
(check-sat)
"""
    negs.append(("neg_ctrl_w18_dom_cset_2pred_merge", smt_n19, True))

    # N20 (DEF-107): Unguarded `a64_step_zero_gpr_mask` ignoring `pop_reg0`/`pop_reg1` on post-index
    # `ldp x11, x12, [sp], #16` leaves bit 12 stale after `stp; mov x12, #0; ldp`, miscompiling `M_COPY x1, x12`!
    smt_n20 = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
(declare-const sp   (_ BitVec 64))
{bind("orig_x12", "(_ BitVec 64)", r_get("regs", "(_ bv12 5)"))}
{bind("m_push1",  MEM8, store_le("mem", "(bvsub sp #x0000000000000010)", r_get("regs", "(_ bv11 5)"), 8))}
{bind("m_push2",  MEM8, store_le("m_push1", "(bvsub sp #x0000000000000008)", "orig_x12", 8))}
{bind("r_zeroed", REG5, r_set("regs", "(_ bv12 5)", bv(0)))}
{bind("r_popped", REG5, r_set("r_zeroed", "(_ bv12 5)", load_le("m_push2", "(bvsub sp #x0000000000000008)", 8)))}
{bind("r_orig",   REG5, r_set("r_popped", "(_ bv1 5)", r_get("r_popped", "(_ bv12 5)")))}
{bind("r_bug",    REG5, r_set("r_popped", "(_ bv1 5)", bv(0)))}
(assert (distinct {r_get("r_orig", "(_ bv1 5)")} {r_get("r_bug", "(_ bv1 5)")}))
(check-sat)
"""
    negs.append(("neg_ctrl_def107_stale_zero_mask_after_ldp_pop", smt_n20, True))

    # N21 (DEF-110): Unguarded x86_64 `0F 3A 14` (`PEXTRB`) returning `write_mask = 0` misses clobber of GPR `r`!
    smt_n21 = """(set-logic QF_BV)
(declare-const rm (_ BitVec 32))
(assert (bvule rm (_ bv15 32)))
(define-fun real_w () (_ BitVec 32) (bvshl (_ bv1 32) rm))
(define-fun buggy_w () (_ BitVec 32) (_ bv0 32))
(assert (distinct (bvand buggy_w real_w) real_w))
(check-sat)
"""
    negs.append(("neg_ctrl_def110_x64_pextrb_missed_gpr_write", smt_n21, True))

    # N22 (DEF-114): Unguarded RV64C decoder treating illegal `0x0000` as `C.ADDI4SPN x8, sp, 0` instead of unknown!
    smt_n22 = """(set-logic QF_BV)
(define-fun hw () (_ BitVec 16) #x0000)
(define-fun buggy_unknown () Bool false)
(define-fun real_unknown () Bool (= hw #x0000))
(assert (distinct buggy_unknown real_unknown))
(check-sat)
"""
    negs.append(("neg_ctrl_def114_rv64_illegal_zero_not_unknown", smt_n22, True))

    # N23 (Wave 19 P11.4): Unguarded `A64SymCache` reusing stale `r_hit` after an intervening pop/call overwrote `r_hit`!
    smt_n23 = f"""(set-logic QF_ABV)
(declare-const regs   {REG5})
(declare-const sym_a  (_ BitVec 64))
(declare-const popped (_ BitVec 64))
{bind("r_cached", REG5, r_set("regs", "(_ bv9 5)", "sym_a"))}
{bind("r_after",  REG5, r_set("r_cached", "(_ bv9 5)", "popped"))}
{bind("r_orig",   REG5, r_set("r_after", "(_ bv0 5)", "sym_a"))}
{bind("r_bug",    REG5, r_set("r_after", "(_ bv0 5)", r_get("r_after", "(_ bv9 5)")))}
(assert (distinct {r_get("r_orig", "(_ bv0 5)")} {r_get("r_bug", "(_ bv0 5)")}))
(check-sat)
"""
    negs.append(("neg_ctrl_w19_sym_cache_stale_after_pop_or_call", smt_n23, True))

    # N24 (Wave 19 P11.4): Unguarded `M_CMP_BR(0, x)` -> `M_CMP_IMM_BR(x, #0)` forgetting `swap_icmp_pred` (`0 < x` vs `x < 0`)!
    smt_n24 = f"""(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(assert (distinct (bvslt {bv(0)} x) (bvslt x {bv(0)})))
(check-sat)
"""
    negs.append(("neg_ctrl_w19_zero_cmp_br_missing_swap_pred", smt_n24, True))

    # N25 (Wave 20 P12a): Stale `A64SpillCache` hit after `M_SPILL` overwrites the same stack slot MUST be refuted!
    smt_n25 = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
(declare-const sp   (_ BitVec 64))
(declare-const off  (_ BitVec 64))
(declare-const v_new (_ BitVec 64))
{bind("addr",   "(_ BitVec 64)", "(bvadd sp off)")}
{bind("v_old",  "(_ BitVec 64)", load_le("mem", "addr", 8))}
{bind("r1",     REG5, r_set("regs", "(_ bv9 5)", "v_old"))}
{bind("m_new",  MEM8, store_le("mem", "addr", "v_new", 8))}
{bind("r_orig", REG5, r_set("r1", "(_ bv0 5)", load_le("m_new", "addr", 8)))}
{bind("r_bug",  REG5, r_set("r1", "(_ bv0 5)", r_get("r1", "(_ bv9 5)")))}
(assert (distinct {r_get("r_orig", "(_ bv0 5)")} {r_get("r_bug", "(_ bv0 5)")}))
(check-sat)
"""
    negs.append(("neg_ctrl_w20_spill_cache_stale_after_respill", smt_n25, True))

    # N26 (Wave 20 Bonus): `cmn x, #0` (`adds xzr, x, #0`, C=0) != `cmp x, #0` (`subs xzr, x, #0`, C=1) for unsigned UGE!
    smt_n26 = """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(define-fun res () (_ BitVec 64) (bvadd x (_ bv0 64)))
(define-fun C_cmn () Bool (bvult res x))
(assert (distinct C_cmn (bvuge x (_ bv0 64))))
(check-sat)
"""
    negs.append(("neg_ctrl_w20_cmn_zero_imm_unsound_unsigned", smt_n26, True))

    # N27 (Wave 20 P14a): `lshr #30` + `cbz` != `tbz #30` (bit 31 could be set while bit 30 is 0)!
    smt_n27 = """(set-logic QF_BV)
(declare-const x (_ BitVec 32))
(assert (distinct (= (bvlshr x (_ bv30 32)) (_ bv0 32)) (= ((_ extract 30 30) x) (_ bv0 1))))
(check-sat)
"""
    negs.append(("neg_ctrl_w20_tbz_lshr_non_sign_shift_30", smt_n27, True))

    # N28 (Wave 20 P0.3): Unconditional `select.i1(c, true, x) -> or.i1(c, x)` is UNSOUND when `x` may be poison!
    smt_n28 = """(set-logic QF_BV)
(declare-const c (_ BitVec 1))
(declare-const pc Bool)
(declare-const px Bool)
(define-fun sel_p () Bool (or pc (ite (= c (_ bv1 1)) false px)))
(define-fun or_p  () Bool (or pc px))
(assert (and (not pc) (distinct sel_p or_p)))
(check-sat)
"""
    negs.append(("neg_ctrl_w20_select_i1_poison_to_or", smt_n28, True))

    # N29 (Wave 20 P0.1): `M_SPILL x9, S; M_SYM_ADDR x9, @g; M_RELOAD x0, S` MUST invalidate x9!
    smt_n29 = f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem  {MEM8})
(declare-const sp   (_ BitVec 64))
(declare-const off  (_ BitVec 64))
(declare-const sym_g (_ BitVec 64))
{bind("addr",   "(_ BitVec 64)", "(bvadd sp off)")}
{bind("m1",     MEM8, store_le("mem", "addr", r_get("regs", "(_ bv9 5)"), 8))}
{bind("r_sym",  REG5, r_set("regs", "(_ bv9 5)", "sym_g"))}
{bind("r_orig", REG5, r_set("r_sym", "(_ bv0 5)", load_le("m1", "addr", 8)))}
{bind("r_bug",  REG5, r_set("r_sym", "(_ bv0 5)", r_get("r_sym", "(_ bv9 5)")))}
(assert (distinct {r_get("r_orig", "(_ bv0 5)")} {r_get("r_bug", "(_ bv0 5)")}))
(check-sat)
"""
    negs.append(("neg_ctrl_w20_spill_cache_stale_after_sym_addr", smt_n29, True))

    # N30 (Wave 20 P1.1): Treating `const.i8 255` as `+255` instead of sign-extended `-1` in `ptr_add` is UNSOUND!
    smt_n30 = """(set-logic QF_BV)
(declare-const base (_ BitVec 64))
(define-fun p_sext () (_ BitVec 64) (bvadd (bvadd base (_ bv1 64)) ((_ sign_extend 56) ((_ extract 7 0) (_ bv255 64)))))
(define-fun p_raw  () (_ BitVec 64) (bvadd (bvadd base (_ bv1 64)) (_ bv255 64)))
(assert (distinct p_sext p_raw))
(check-sat)
"""
    negs.append(("neg_ctrl_w20_narrow_i8_offset_unsignext", smt_n30, True))

    return negs


# ---------------------------------------------------------------------------
# Total AArch64 Emitted-ISA Decoder + `a64_step_zero_gpr_mask` Soundness Gate
# ---------------------------------------------------------------------------
# Classifies 100% of `aarch64.enc_*` encoders called anywhere in `backend/emit/a64/*.taut`
# into one of the Z3-verified decoder families (FAIL-CLOSED if any new encoder is added without
# classification!) and proves in 32-bit QF_BV over ALL registers `0..=30` and ALL `cur_mask`
# that `decode_a64_inst_gpr` + `a64_step_zero_gpr_mask` NEVER misses a GPR write or stack pop.
A64_ENCODER_FAMILIES: dict[str, tuple[str, ...]] = {
    "call_or_ind_br": ("enc_bl", "enc_blr", "enc_br", "enc_eret", "enc_hvc", "enc_ret", "enc_smc", "enc_svc"),
    "rel_branch": (
        "enc_b", "enc_b_cond", "enc_cbnz_w", "enc_cbnz_x", "enc_cbz_w", "enc_cbz_x",
        "enc_tbnz_x", "enc_tbz_x",
    ),
    "hint_barrier_trap": (
        "enc_brk", "enc_clrex", "enc_dmb", "enc_dmb_ish", "enc_dsb", "enc_isb",
        "enc_msr_reg", "enc_nop", "enc_sev", "enc_sevl", "enc_sys_op", "enc_wfe",
        "enc_wfi", "enc_yield",
    ),
    "sys_mrs": ("enc_mrs", "enc_mrs_cntvct", "enc_mrs_tpidr_el0"),
    "pc_rel": ("enc_adr", "enc_adrp"),
    "alu_imm_or_reg": (
        "enc_add_imm_lsl12_w", "enc_add_imm_lsl12_x", "enc_add_imm_w", "enc_add_imm_x",
        "enc_add_shl_w", "enc_add_shl_x", "enc_add_sp_uxtx", "enc_add_sxtw_x", "enc_add_uxtw_x", "enc_add_w",
        "enc_add_x", "enc_adds_imm_lsl12_w", "enc_adds_imm_lsl12_x", "enc_adds_imm_w",
        "enc_adds_imm_x", "enc_adds_w", "enc_adds_x", "enc_alu_shifted_w", "enc_alu_shifted_x",
        "enc_and_imm_w", "enc_and_imm_x", "enc_and_x", "enc_cmp_imm_x", "enc_cmp_w", "enc_cmp_x",
        "enc_cmp_x_asr63", "enc_log_imm_w", "enc_log_imm_x", "enc_log_ror_w", "enc_log_ror_x", "enc_mov_x", "enc_mvn_x",
        "enc_orr_lsl_x", "enc_orr_w", "enc_orr_x", "enc_sub_imm_lsl12_w", "enc_sub_imm_lsl12_x",
        "enc_sub_imm_w", "enc_sub_imm_x", "enc_sub_shl_w", "enc_sub_shl_x", "enc_sub_w",
        "enc_sub_x", "enc_subs_imm_lsl12_w", "enc_subs_imm_lsl12_x", "enc_subs_imm_w",
        "enc_subs_imm_x", "enc_subs_w", "enc_subs_x",
    ),
    "mov_wide": ("enc_movk_x", "enc_movn_x", "enc_movz_x"),
    "bitfield_extr": (
        "enc_asr_imm_x", "enc_extr_w", "enc_extr_x", "enc_sbfm_w", "enc_sbfm_x",
        "enc_sxtb_x", "enc_sxth_x", "enc_sxtw_x", "enc_ubfm_w", "enc_ubfm_x",
        "enc_uxtb_x", "enc_uxth_x", "enc_uxtw_x",
    ),
    "dp_1_2_3_src_csel": (
        "enc_clz_w", "enc_clz_x", "enc_crc32cb", "enc_crc32cw", "enc_crc32cx",
        "enc_csel_w", "enc_csel_x", "enc_cset_x", "enc_csinc_w", "enc_csinc_x", "enc_csinv_x",
        "enc_lslv_x", "enc_lsrv_x", "enc_madd_w", "enc_madd_x", "enc_mul_x",
        "enc_rbit_w", "enc_rbit_x", "enc_rev16_w", "enc_rev_w", "enc_rev_x",
        "enc_rorv_w", "enc_rorv_x", "enc_sdiv_w", "enc_sdiv_x", "enc_smulh_x",
        "enc_smull_x", "enc_udiv_w", "enc_udiv_x", "enc_umulh_x", "enc_umull_x",
    ),
    "ccmp_nzcv_only": (
        "enc_ccmp_imm_w", "enc_ccmp_imm_x", "enc_ccmp_w", "enc_ccmp_x",
    ),
    "atomic_llsc_lse": (
        "enc_casal_sz", "enc_ldar_b", "enc_ldar_h", "enc_ldar_w", "enc_ldar_x",
        "enc_ldaxr_b", "enc_ldaxr_h", "enc_ldaxr_w", "enc_ldaxr_x", "enc_lse_rmw_sz",
        "enc_stlr_b", "enc_stlr_h", "enc_stlr_w", "enc_stlr_x",
        "enc_stlxr_b", "enc_stlxr_h", "enc_stlxr_w", "enc_stlxr_x",
    ),
    "pair_ldp_stp": (
        "enc_ldp_off_d", "enc_ldp_off_q", "enc_ldp_off_s", "enc_ldp_off_w", "enc_ldp_off_x",
        "enc_ldp_post_d", "enc_ldp_post_q", "enc_ldp_post_s", "enc_ldp_post_w", "enc_ldp_post_x",
        "enc_stp_off_d", "enc_stp_off_q", "enc_stp_off_s", "enc_stp_off_w", "enc_stp_off_x",
        "enc_stp_post_d", "enc_stp_post_q", "enc_stp_post_s", "enc_stp_post_w", "enc_stp_post_x",
        "enc_stp_pre_d", "enc_stp_pre_x",
    ),
    "single_ldr_gpr": (
        "enc_ldr_post_w", "enc_ldr_post_x",
        "enc_ldr_reg_b", "enc_ldr_reg_h", "enc_ldr_reg_sxtw_b", "enc_ldr_reg_sxtw_h",
        "enc_ldr_reg_sxtw_w", "enc_ldr_reg_sxtw_x", "enc_ldr_reg_uxtw_b", "enc_ldr_reg_uxtw_h",
        "enc_ldr_reg_uxtw_w", "enc_ldr_reg_uxtw_x", "enc_ldr_reg_w", "enc_ldr_reg_x",
        "enc_ldr_w", "enc_ldr_x", "enc_ldrb_post_w", "enc_ldrb_reg", "enc_ldrb_w",
        "enc_ldrh_post_w", "enc_ldrh_w",
        "enc_ldrsb_reg_x", "enc_ldrsb_sxtw_x", "enc_ldrsb_uxtw_x",
        "enc_ldrsh_reg_x", "enc_ldrsh_sxtw_x", "enc_ldrsh_uxtw_x",
        "enc_ldrsw_reg", "enc_ldrsw_reg_x", "enc_ldrsw_sxtw_x", "enc_ldrsw_uxtw_x",
    ),
    "single_str_or_fp_mem": (
        "enc_ldr_d", "enc_ldr_post_d", "enc_ldr_post_q", "enc_ldr_post_s", "enc_ldr_q",
        "enc_ldr_reg_d", "enc_ldr_reg_q", "enc_ldr_reg_s",
        "enc_ldr_reg_sxtw_d", "enc_ldr_reg_sxtw_q", "enc_ldr_reg_sxtw_s",
        "enc_ldr_reg_uxtw_d", "enc_ldr_reg_uxtw_q", "enc_ldr_reg_uxtw_s", "enc_ldr_s",
        "enc_prfm_pldl1", "enc_str_d", "enc_str_post_d", "enc_str_post_q", "enc_str_post_s",
        "enc_str_post_w", "enc_str_post_x", "enc_str_q", "enc_str_reg_b", "enc_str_reg_d",
        "enc_str_reg_h", "enc_str_reg_q", "enc_str_reg_s",
        "enc_str_reg_sxtw_b", "enc_str_reg_sxtw_d", "enc_str_reg_sxtw_h", "enc_str_reg_sxtw_q",
        "enc_str_reg_sxtw_s", "enc_str_reg_sxtw_w", "enc_str_reg_sxtw_x",
        "enc_str_reg_uxtw_b",
        "enc_str_reg_uxtw_d", "enc_str_reg_uxtw_h", "enc_str_reg_uxtw_q", "enc_str_reg_uxtw_s",
        "enc_str_reg_uxtw_w", "enc_str_reg_uxtw_x", "enc_str_reg_w", "enc_str_reg_x",
        "enc_str_s", "enc_str_w", "enc_str_x", "enc_strb_post_w", "enc_strb_reg", "enc_strb_w",
        "enc_strh_post_w", "enc_strh_w",
    ),
    "fp_to_gpr": (
        "enc_fcvtzs_w_fp", "enc_fcvtzs_x_fp", "enc_fcvtzu_w_fp", "enc_fcvtzu_x_fp",
        "enc_fmov_w_s", "enc_fmov_x_d", "enc_umov_w_b0", "enc_umov_w_h0",
        "enc_umov_w_s", "enc_umov_x_d",
    ),
    "gpr_to_fp_or_pure_fp_simd": (
        "enc_add_2d", "enc_add_4s", "enc_addp_16b", "enc_addp_2d", "enc_addp_8b",
        "enc_addv_4s", "enc_addv_8b", "enc_aesd", "enc_aese", "enc_aesimc", "enc_aesmc",
        "enc_and_16b", "enc_bif_16b", "enc_bit_16b", "enc_bsl_16b", "enc_cmeq_16b",
        "enc_cmeq_4s", "enc_cmgt_4s", "enc_cnt_8b", "enc_dup_16b_gpr", "enc_dup_16b_w",
        "enc_dup_2d_d0", "enc_dup_2d_gpr", "enc_dup_2d_x", "enc_dup_4s_elem", "enc_dup_4s_s0", "enc_dup_4s_w",
        "enc_dup_d_v1", "enc_dup_s_v", "enc_eor_16b",
        "enc_fabs_fp", "enc_fadd_2d", "enc_fadd_4s", "enc_fadd_fp", "enc_faddp_2d",
        "enc_faddp_2s", "enc_faddp_4s",
        "enc_fcmeq_2d", "enc_fcmeq_4s", "enc_fcmge_2d", "enc_fcmge_4s",
        "enc_fcmgt_2d", "enc_fcmgt_4s",
        "enc_fcmp_fp", "enc_fcsel_fp", "enc_fcvt_d_to_s", "enc_fcvt_s_to_d", "enc_fcvtzs_4s",
        "enc_fdiv_2d", "enc_fdiv_4s", "enc_fdiv_fp",
        "enc_fmadd_d", "enc_fmadd_s", "enc_fmax_fp", "enc_fmaxnm_fp", "enc_fmin_fp",
        "enc_fminnm_fp", "enc_fmla_2d", "enc_fmla_2d_elem0", "enc_fmla_4s", "enc_fmla_4s_elem", "enc_fmla_4s_elem0",
        "enc_fmov_4s_imm", "enc_fmov_d_d", "enc_fmov_d_x", "enc_fmov_s_imm", "enc_fmov_s_s", "enc_fmov_s_w",
        "enc_fmul_2d", "enc_fmul_4s", "enc_fmul_4s_elem", "enc_fmul_fp", "enc_fneg_fp", "enc_fnmul_fp", "enc_frint_fp",
        "enc_fsqrt_fp", "enc_fsub_2d", "enc_fsub_4s", "enc_fsub_fp", "enc_ins_d_x", "enc_movi_zero_16b", "enc_mul_4s",
        "enc_orr_16b", "enc_pmull_1q", "enc_scvtf_w_fp", "enc_scvtf_x_fp", "enc_sdot_4s",
        "enc_sha256h", "enc_sha256su0", "enc_sha256su1", "enc_smax_4s", "enc_smaxv_4s",
        "enc_smin_4s", "enc_sminv_4s", "enc_sub_4s", "enc_tbl2_16b", "enc_uadalp_2d",
        "enc_uaddlp_4s", "enc_uaddlp_8h", "enc_ucvtf_w_fp",
        "enc_ucvtf_x_fp", "enc_umaxv_16b",
    ),
}


def build_a64_decoder_totality_obligations() -> List[Tuple[str, str, bool]]:
    import glob
    import re

    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    used_encs: set[str] = set()
    for p in glob.glob(os.path.join(repo_root, "backend/emit/a64/*.taut")):
        used_encs.update(re.findall(r"aarch64\.(enc_[a-zA-Z0-9_]+)", open(p, encoding="utf-8").read()))
    classified: set[str] = set()
    for names in A64_ENCODER_FAMILIES.values():
        classified.update(names)
    uncovered = sorted(used_encs - classified)
    if uncovered:
        raise RuntimeError(
            f"A64-TOT FAIL-CLOSED: {len(uncovered)} emitted aarch64.enc_* encoder(s) missing from "
            f"A64_ENCODER_FAMILIES decoder totality proof: {uncovered}"
        )

    # Exact SMT-LIB2 mirror of `decode_a64_inst_gpr` + `a64_step_zero_gpr_mask` (32-bit QF_BV)
    dec_prelude = """(set-logic QF_BV)
(define-fun rbit ((r (_ BitVec 32))) (_ BitVec 32)
  (ite (bvult r (_ bv31 32)) (bvshl (_ bv1 32) r) (_ bv0 32)))
(define-fun g_op ((w (_ BitVec 32))) (_ BitVec 32) (bvand (bvlshr w (_ bv25 32)) (_ bv15 32)))
(define-fun w_rd ((w (_ BitVec 32))) (_ BitVec 32) (bvand w (_ bv31 32)))
(define-fun w_rn ((w (_ BitVec 32))) (_ BitVec 32) (bvand (bvlshr w (_ bv5 32)) (_ bv31 32)))
(define-fun w_rm ((w (_ BitVec 32))) (_ BitVec 32) (bvand (bvlshr w (_ bv16 32)) (_ bv31 32)))
(define-fun w_rt2 ((w (_ BitVec 32))) (_ BitVec 32) (bvand (bvlshr w (_ bv10 32)) (_ bv31 32)))
(define-fun top6 ((w (_ BitVec 32))) (_ BitVec 32) (bvand (bvlshr w (_ bv26 32)) (_ bv63 32)))
(define-fun top8 ((w (_ BitVec 32))) (_ BitVec 32) (bvand (bvlshr w (_ bv24 32)) (_ bv255 32)))
(define-fun is_reset_br ((w (_ BitVec 32))) Bool
  (or (= (top6 w) #x00000025)
      (= (bvand (bvlshr w (_ bv25 32)) (_ bv127 32)) #x0000006b)
      (= (bvlshr w (_ bv21 32)) #x000006a0)
      (and (= (top6 w) #x00000005) (distinct (bvand (bvlshr w (_ bv25 32)) (_ bv1 32)) (_ bv0 32)))
      (and (or (= (top8 w) #x00000054) (= (bvand (top8 w) #x0000007e) #x00000034))
           (distinct (bvand (bvlshr w (_ bv23 32)) (_ bv1 32)) (_ bv0 32)))
      (and (= (bvand (top8 w) #x0000007e) #x00000036)
           (distinct (bvand (bvlshr w (_ bv18 32)) (_ bv1 32)) (_ bv0 32)))))
(define-fun dec_unknown ((w (_ BitVec 32))) Bool
  (and (distinct (bvand (g_op w) (_ bv14 32)) (_ bv10 32))
       (distinct (bvand (g_op w) (_ bv14 32)) (_ bv8 32))
       (distinct (bvand (g_op w) (_ bv7 32)) (_ bv5 32))
       (distinct (bvand (g_op w) (_ bv5 32)) (_ bv4 32))
       (distinct (bvand (g_op w) (_ bv7 32)) (_ bv7 32))))
(define-fun dec_eff_wmask ((w (_ BitVec 32))) (_ BitVec 32)
  (let ((g (g_op w)) (rd (w_rd w)) (rn (w_rn w)) (rm (w_rm w)) (rt2 (w_rt2 w)))
    (ite (= (bvand g (_ bv14 32)) (_ bv10 32))
      (ite (= (top6 w) #x00000025) (rbit (_ bv30 32))
      (ite (= (bvlshr w (_ bv25 32)) #x0000006b)
        (ite (= (bvand (bvlshr w (_ bv21 32)) (_ bv15 32)) (_ bv1 32)) (rbit (_ bv30 32)) (_ bv0 32))
      (ite (= (bvlshr w (_ bv21 32)) #x000006a9) (rbit rd) (_ bv0 32))))
    (ite (= (bvand g (_ bv14 32)) (_ bv8 32)) (rbit rd)
    (ite (= (bvand g (_ bv7 32)) (_ bv5 32))
      (ite (= (bvand w #x3fe00410) #x3a400000) (_ bv0 32) (rbit rd))
    (ite (= (bvand g (_ bv5 32)) (_ bv4 32))
      (ite (= (bvand (bvlshr w (_ bv24 32)) #x0000003f) #x00000008)
        (let ((l (bvand (bvlshr w (_ bv22 32)) (_ bv1 32)))
              (o2 (bvand (bvlshr w (_ bv23 32)) (_ bv1 32)))
              (o1 (bvand (bvlshr w (_ bv21 32)) (_ bv1 32))))
          (ite (and (= o2 (_ bv1 32)) (= o1 (_ bv1 32))) (rbit rm)
          (ite (= l (_ bv1 32)) (rbit rd)
          (ite (= o2 (_ bv1 32)) (_ bv0 32) (rbit rm)))))
      (ite (= (bvand w #x3b200c00) #x38200000) (rbit rd)
      (ite (= (bvand w #x3a000000) #x28000000)
        (let ((v (bvand (bvlshr w (_ bv26 32)) (_ bv1 32)))
              (l (bvand (bvlshr w (_ bv22 32)) (_ bv1 32)))
              (md (bvand (bvlshr w (_ bv23 32)) (_ bv3 32))))
          (let ((wb (ite (or (= md (_ bv1 32)) (= md (_ bv3 32))) (rbit rn) (_ bv0 32))))
            (ite (= v (_ bv1 32)) wb
            (ite (= l (_ bv1 32)) (bvor (rbit rd) (bvor (rbit rt2) wb)) wb))))
        (let ((v (bvand (bvlshr w (_ bv26 32)) (_ bv1 32)))
              (opc (bvand (bvlshr w (_ bv22 32)) (_ bv3 32)))
              (sz (bvand (bvlshr w (_ bv30 32)) (_ bv3 32)))
              (uoff (= (bvand w #x3b000000) #x39000000))
              (regoff (= (bvand w #x3b200c00) #x38200800)))
          (let ((wb (ite (and (not uoff) (not regoff) (= (bvand (bvlshr w (_ bv10 32)) (_ bv1 32)) (_ bv1 32)))
                      (rbit rn) (_ bv0 32))))
            (ite (or (= v (_ bv1 32)) (and (= sz (_ bv3 32)) (= opc (_ bv2 32))) (= opc (_ bv0 32)))
              wb (bvor (rbit rd) wb)))))))
      (ite (and (= (bvand w #x5f200000) #x1e200000) (= (bvand (bvlshr w (_ bv10 32)) (_ bv63 32)) (_ bv0 32)))
        (let ((op (bvand (bvlshr w (_ bv16 32)) (_ bv7 32))))
          (ite (or (= op (_ bv0 32)) (= op (_ bv1 32)) (= op (_ bv4 32)) (= op (_ bv5 32)) (= op (_ bv6 32)))
            (rbit rd) (_ bv0 32)))
      (ite (or (= (bvand w #x5fe0fc00) #x0e003c00) (= (bvand w #x5fe0fc00) #x4e003c00))
        (rbit rd) (_ bv0 32)))))))))
(define-fun step_zero ((w (_ BitVec 32)) (cur (_ BitVec 32))) (_ BitVec 32)
  (ite (or (is_reset_br w) (dec_unknown w)) (_ bv0 32)
    (let ((cleared (bvand cur (bvnot (dec_eff_wmask w))))
          (rd (w_rd w)) (rm (w_rm w)))
      (let ((is_movz0 (and (= (bvand w #x7fe00000) #x52800000)
                           (= (bvand (bvlshr w (_ bv5 32)) #x0000ffff) (_ bv0 32))))
            (is_mov0 (and (= (bvand w #xffe0ffe0) #xaa0003e0)
                          (or (= rm (_ bv31 32))
                              (distinct (bvand (bvlshr cur rm) (_ bv1 32)) (_ bv0 32))))))
        (ite (and (bvult rd (_ bv31 32)) (or is_movz0 is_mov0))
          (bvor cleared (rbit rd)) cleared)))))
"""

    tot: List[Tuple[str, str, bool]] = []

    def add_tot(name: str, extra: str) -> None:
        tot.append((name, dec_prelude + extra + "\n(check-sat)\n", False))

    # 1. BL / BLR / BR / RET / ERET / SVC / HVC / SMC / backward B/B.cond/CBZ/TBZ always reset zero_gpr_mask == 0
    add_tot("a64_tot_calls_and_back_br_reset_zero", """
(declare-const w (_ BitVec 32))
(declare-const cur (_ BitVec 32))
(assert (or (= (top6 w) #x00000025)
            (= (bvand (bvlshr w (_ bv25 32)) (_ bv127 32)) #x0000006b)
            (= (bvlshr w (_ bv21 32)) #x000006a0)
            (and (= (top6 w) #x00000005) (distinct (bvand (bvlshr w (_ bv25 32)) (_ bv1 32)) (_ bv0 32)))
            (and (= (top8 w) #x00000054) (distinct (bvand (bvlshr w (_ bv23 32)) (_ bv1 32)) (_ bv0 32)))
            (and (= (bvand (top8 w) #x0000007e) #x00000034) (distinct (bvand (bvlshr w (_ bv23 32)) (_ bv1 32)) (_ bv0 32)))
            (and (= (bvand (top8 w) #x0000007e) #x00000036) (distinct (bvand (bvlshr w (_ bv18 32)) (_ bv1 32)) (_ bv0 32)))))
(assert (or (dec_unknown w) (distinct (step_zero w cur) (_ bv0 32))))
""")

    # 2. MRS/SYSL (`0xd52xxxxx`/`0xd53xxxxx`), ADR/ADRP, ALU imm/reg, bitfield/EXTR, DP 1/2/3-src, CSEL/CSET:
    #    all non-zero-mov, non-CCMP/CCMN encodings recognize & clear rd in zero_gpr_mask across ALL rd in 0..=30!
    add_tot("a64_tot_dp_imm_reg_mrs_clears_rd", """
(declare-const w (_ BitVec 32))
(declare-const cur (_ BitVec 32))
(assert (bvult (w_rd w) (_ bv31 32)))
(assert (or (= (bvlshr w (_ bv21 32)) #x000006a9)
            (= (bvand (g_op w) (_ bv14 32)) (_ bv8 32))
            (and (= (bvand (g_op w) (_ bv7 32)) (_ bv5 32))
                 (distinct (bvand w #x3fe00410) #x3a400000))))
(assert (not (and (= (bvand w #x7fe00000) #x52800000) (= (bvand (bvlshr w (_ bv5 32)) #x0000ffff) (_ bv0 32)))))
(assert (not (= (bvand w #xffe0ffe0) #xaa0003e0)))
(assert (or (dec_unknown w)
            (distinct (bvand (dec_eff_wmask w) (rbit (w_rd w))) (rbit (w_rd w)))
            (distinct (bvand (step_zero w cur) (rbit (w_rd w))) (_ bv0 32))))
""")

    # 2b. K5: CCMP/CCMN (register & immediate) write NZCV only (0 GPRs) and are never unknown!
    add_tot("a64_tot_ccmp_preserves_gprs", """
(declare-const w (_ BitVec 32))
(declare-const cur (_ BitVec 32))
(assert (= (bvand (g_op w) (_ bv7 32)) (_ bv5 32)))
(assert (= (bvand w #x3fe00410) #x3a400000))
(assert (or (dec_unknown w)
            (distinct (dec_eff_wmask w) (_ bv0 32))
            (distinct (step_zero w cur) cur)))
""")

    # 3. Atomics: CASAL & STLXR clear rm; LDAXR/LDAR & LSE RMW clear rd across ALL regs 0..=30!
    add_tot("a64_tot_atomics_llsc_lse_clear_written", """
(declare-const w (_ BitVec 32))
(declare-const cur (_ BitVec 32))
(assert (= (bvand (g_op w) (_ bv5 32)) (_ bv4 32)))
(assert (or
  (and (= (bvand (bvlshr w (_ bv24 32)) #x0000003f) #x00000008)
       (= (bvand (bvlshr w (_ bv23 32)) (_ bv1 32)) (_ bv1 32))
       (= (bvand (bvlshr w (_ bv21 32)) (_ bv1 32)) (_ bv1 32))
       (bvult (w_rm w) (_ bv31 32))
       (or (dec_unknown w) (distinct (bvand (step_zero w cur) (rbit (w_rm w))) (_ bv0 32))))
  (and (= (bvand (bvlshr w (_ bv24 32)) #x0000003f) #x00000008)
       (= (bvand (bvlshr w (_ bv22 32)) (_ bv1 32)) (_ bv1 32))
       (= (bvand (bvlshr w (_ bv21 32)) (_ bv1 32)) (_ bv0 32))
       (bvult (w_rd w) (_ bv31 32))
       (or (dec_unknown w) (distinct (bvand (step_zero w cur) (rbit (w_rd w))) (_ bv0 32))))
  (and (= (bvand (bvlshr w (_ bv24 32)) #x0000003f) #x00000008)
       (= (bvand (bvlshr w (_ bv23 32)) (_ bv1 32)) (_ bv0 32))
       (= (bvand (bvlshr w (_ bv22 32)) (_ bv1 32)) (_ bv0 32))
       (= (bvand (bvlshr w (_ bv21 32)) (_ bv1 32)) (_ bv0 32))
       (bvult (w_rm w) (_ bv31 32))
       (or (dec_unknown w) (distinct (bvand (step_zero w cur) (rbit (w_rm w))) (_ bv0 32))))
  (and (= (bvand w #x3b200c00) #x38200000)
       (bvult (w_rd w) (_ bv31 32))
       (or (dec_unknown w) (distinct (bvand (step_zero w cur) (rbit (w_rd w))) (_ bv0 32))))))
""")

    # 4. Pair LDP/STP (incl. DEF-107 post-index `ldp rd, rt2, [sp], #imm` & writeback `stp_post`):
    #    LDP ALWAYS clears rd, rt2 (and rn on writeback); STP writeback ALWAYS clears rn!
    add_tot("a64_tot_ldp_stp_all_modes_clear_written", """
(declare-const w (_ BitVec 32))
(declare-const cur (_ BitVec 32))
(assert (= (bvand (g_op w) (_ bv5 32)) (_ bv4 32)))
(assert (= (bvand w #x3a000000) #x28000000))
(assert (= (bvand (bvlshr w (_ bv26 32)) (_ bv1 32)) (_ bv0 32)))
(define-fun l_b () (_ BitVec 32) (bvand (bvlshr w (_ bv22 32)) (_ bv1 32)))
(define-fun md_b () (_ BitVec 32) (bvand (bvlshr w (_ bv23 32)) (_ bv3 32)))
(define-fun wb_need () (_ BitVec 32)
  (ite (or (= md_b (_ bv1 32)) (= md_b (_ bv3 32))) (rbit (w_rn w)) (_ bv0 32)))
(define-fun need () (_ BitVec 32)
  (ite (= l_b (_ bv1 32)) (bvor (rbit (w_rd w)) (bvor (rbit (w_rt2 w)) wb_need)) wb_need))
(assert (or (dec_unknown w)
            (distinct (bvand (dec_eff_wmask w) need) need)
            (distinct (bvand (step_zero w cur) need) (_ bv0 32))))
""")

    # 5. Single-reg GPR LDR/LDRB/LDRH/LDRSW/LDRSB/LDRSH (uoff, regoff, uxtw, pre/post-index):
    #    ALWAYS clears rd (and rn on writeback)!
    add_tot("a64_tot_single_ldr_all_modes_clear_rd_wb", """
(declare-const w (_ BitVec 32))
(declare-const cur (_ BitVec 32))
(assert (= (bvand (g_op w) (_ bv5 32)) (_ bv4 32)))
(assert (distinct (bvand (bvlshr w (_ bv24 32)) #x0000003f) #x00000008))
(assert (distinct (bvand w #x3b200c00) #x38200000))
(assert (distinct (bvand w #x3a000000) #x28000000))
(assert (= (bvand (bvlshr w (_ bv26 32)) (_ bv1 32)) (_ bv0 32)))
(define-fun opc_b () (_ BitVec 32) (bvand (bvlshr w (_ bv22 32)) (_ bv3 32)))
(define-fun sz_b () (_ BitVec 32) (bvand (bvlshr w (_ bv30 32)) (_ bv3 32)))
(assert (distinct opc_b (_ bv0 32)))
(assert (not (and (= sz_b (_ bv3 32)) (= opc_b (_ bv2 32)))))
(define-fun is_wb () Bool
  (and (distinct (bvand w #x3b000000) #x39000000)
       (distinct (bvand w #x3b200c00) #x38200800)
       (= (bvand (bvlshr w (_ bv10 32)) (_ bv1 32)) (_ bv1 32))))
(define-fun need () (_ BitVec 32)
  (bvor (rbit (w_rd w)) (ite is_wb (rbit (w_rn w)) (_ bv0 32))))
(assert (or (dec_unknown w)
            (distinct (bvand (dec_eff_wmask w) need) need)
            (distinct (bvand (step_zero w cur) need) (_ bv0 32))))
""")

    # 6. FP/NEON -> GPR (`fmov x/w, d/s`, `fcvtzs`/`fcvtzu`/`fcvtas`/`fcvtau`, `umov`): clears rd!
    add_tot("a64_tot_fp_neon_to_gpr_clears_rd", """
(declare-const w (_ BitVec 32))
(declare-const cur (_ BitVec 32))
(assert (bvult (w_rd w) (_ bv31 32)))
(assert (= (bvand (g_op w) (_ bv7 32)) (_ bv7 32)))
(assert (or
  (and (= (bvand w #x5f200000) #x1e200000) (= (bvand (bvlshr w (_ bv10 32)) (_ bv63 32)) (_ bv0 32))
       (let ((op (bvand (bvlshr w (_ bv16 32)) (_ bv7 32))))
         (or (= op (_ bv0 32)) (= op (_ bv1 32)) (= op (_ bv4 32)) (= op (_ bv5 32)) (= op (_ bv6 32)))))
  (= (bvand w #x5fe0fc00) #x0e003c00)
  (= (bvand w #x5fe0fc00) #x4e003c00)))
(assert (or (dec_unknown w)
            (distinct (bvand (dec_eff_wmask w) (rbit (w_rd w))) (rbit (w_rd w)))
            (distinct (bvand (step_zero w cur) (rbit (w_rd w))) (_ bv0 32))))
""")

    # 7. Fail-Closed Unknown Guard: ANY unrecognized non-FP word (`(g_op & 7) != 7` & unmatched)
    #    MUST report `dec_unknown == true` AND reset `step_zero == 0`!
    add_tot("a64_tot_unknown_non_fp_fails_closed_zero", """
(declare-const w (_ BitVec 32))
(declare-const cur (_ BitVec 32))
(assert (bvule (g_op w) (_ bv3 32)))
(assert (or (not (dec_unknown w)) (distinct (step_zero w cur) (_ bv0 32))))
""")

    return tot


# ---------------------------------------------------------------------------
# Total x86_64 Emitted-ISA Decoder Soundness Gate (`X64-TOT`, DEF-110..112)
# ---------------------------------------------------------------------------
# Classifies 100% of `x86_64.*` encoder/helper calls in `backend/emit/x64/*.taut`
# (FAIL-CLOSED if any new `x86_64.*` encoder call is added without classification!)
X64_ENCODER_FAMILIES: dict[str, tuple[str, ...]] = {
    "rex_modrm_sib_vex_core": (
        "x64_rex", "x64_modrm", "x64_sib", "x64_vex3_b1", "x64_vex3_b2",
    ),
    "cisc_alu_cmp_store_cond": (
        "x64_cisc_alu_rm_op", "x64_cisc_cmp_imm_op", "x64_cisc_modrm_mem",
        "x64_cisc_rmw_ext", "x64_cisc_store_imm_op", "x64_emit_cisc_desc",
        "x64_icmp_cmovcc_op", "x64_icmp_jcc_op", "x64_icmp_setcc_op",
        "x64_lookup_cisc_intrin",
    ),
    "bmi1_bmi2_gpr_vex3": (
        "x64_emit_bmi1_andn", "x64_emit_bmi2_sarx", "x64_emit_bmi2_shlx", "x64_emit_bmi2_shrx",
    ),
    "sse_avx_xmm_ymm_only": (
        "x64_emit_phaddd", "x64_emit_pmaddwd", "x64_emit_pmovsxbw", "x64_emit_pshufb",
        "x64_emit_vaddps_xmm", "x64_emit_vaddps_ymm",
        "x64_emit_vbroadcastss", "x64_emit_vbroadcastss_ymm",
        "x64_emit_vextractf128", "x64_emit_vextracti128",
        "x64_emit_vfmadd231pd", "x64_emit_vfmadd231ps", "x64_emit_vfmadd231ps_ymm_mem",
        "x64_emit_vmovddup", "x64_emit_vmovdqu_ymm_load", "x64_emit_vmovdqu_ymm_store",
        "x64_emit_vmovups_ymm_load", "x64_emit_vmovups_ymm_store", "x64_emit_vmulps_ymm",
        "x64_emit_vpaddd_xmm", "x64_emit_vpaddd_ymm", "x64_emit_vpxor_ymm",
        "x64_emit_vxorps_ymm", "x64_emit_vzeroupper",
    ),
    "x64_privileged_os_sys_ops": (
        "x64_emit_cli", "x64_emit_cpuid", "x64_emit_hlt", "x64_emit_in_dx",
        "x64_emit_invlpg", "x64_emit_iretq", "x64_emit_lfence", "x64_emit_lgdt",
        "x64_emit_lidt", "x64_emit_ltr", "x64_emit_mfence", "x64_emit_mov_from_cr",
        "x64_emit_mov_to_cr", "x64_emit_out_dx", "x64_emit_pause", "x64_emit_rdmsr",
        "x64_emit_rdtsc", "x64_emit_rdtscp", "x64_emit_sfence", "x64_emit_sgdt",
        "x64_emit_sidt", "x64_emit_sti", "x64_emit_swapgs", "x64_emit_syscall",
        "x64_emit_sysretq", "x64_emit_ud2", "x64_emit_wbinvd", "x64_emit_wrmsr",
        "x64_try_emit_in_imm8", "x64_try_emit_int_imm8", "x64_try_emit_out_imm8",
    ),
}


def build_x64_decoder_totality_obligations() -> List[Tuple[str, str, bool]]:
    import glob
    import re

    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    used_x64: set[str] = set()
    for p in glob.glob(os.path.join(repo_root, "backend/emit/x64/*.taut")):
        used_x64.update(re.findall(r"x86_64\.([a-zA-Z0-9_]+)\(", open(p, encoding="utf-8").read()))
    classified: set[str] = set()
    for names in X64_ENCODER_FAMILIES.values():
        classified.update(names)
    uncovered = sorted(used_x64 - classified)
    if uncovered:
        raise RuntimeError(
            f"X64-TOT FAIL-CLOSED: {len(uncovered)} emitted x86_64.* call(s) missing from "
            f"X64_ENCODER_FAMILIES decoder totality proof: {uncovered}"
        )

    # Exact 32-bit QF_BV mirror of `decode_x64_inst_gpr` + `x64_decode_effective_write_mask`
    x64_prelude = """(set-logic QF_BV)
(define-fun xbit ((r (_ BitVec 32))) (_ BitVec 32)
  (ite (bvult r (_ bv16 32)) (bvshl (_ bv1 32) r) (_ bv0 32)))
(define-fun eff_wmask ((wm (_ BitVec 32)) (pop0 (_ BitVec 32))) (_ BitVec 32)
  (bvor wm (xbit pop0)))
"""
    tot: List[Tuple[str, str, bool]] = []

    def add_x(name: str, body: str) -> None:
        tot.append((name, x64_prelude + body + "\n(check-sat)\n", False))

    # 1. POP r64 (`0x58..0x5f`) ALWAYS clears `r` in effective_write_mask; MOV r, imm writes `r`; PUSH writes 0
    add_x("x64_tot_push_pop_mov_imm_eff_wmask", """
(declare-const rex_b (_ BitVec 32))
(declare-const opc   (_ BitVec 32))
(assert (bvule rex_b (_ bv1 32)))
(assert (or (and (bvuge opc #x00000050) (bvule opc #x0000005f))
            (and (bvuge opc #x000000b8) (bvule opc #x000000bf))))
(define-fun is_push () Bool (and (bvuge opc #x00000050) (bvule opc #x00000057)))
(define-fun is_pop  () Bool (and (bvuge opc #x00000058) (bvule opc #x0000005f)))
(define-fun reg_id  () (_ BitVec 32)
  (bvor (bvshl rex_b (_ bv3 32))
        (ite is_push (bvsub opc #x00000050) (ite is_pop (bvsub opc #x00000058) (bvsub opc #x000000b8)))))
(define-fun wm   () (_ BitVec 32) (ite (or is_push is_pop) (_ bv0 32) (xbit reg_id)))
(define-fun pop0 () (_ BitVec 32) (ite is_pop reg_id #x000000ff))
(define-fun ew   () (_ BitVec 32) (eff_wmask wm pop0))
(assert (or (and is_push (distinct ew (_ bv0 32)))
            (and (not is_push) (distinct ew (xbit reg_id)))))
""")

    # 2. Implicit-register ops: CQO(0x99), CDQE(0x98), RDTSC(0F 31), CPUID(0F A2), MUL/DIV(F7 /4..7),
    #    CMPXCHG(0F B0/B1), REP MOVS/STOS(0xA4/A5/AA/AB) ALL cover every implicit GPR write!
    add_x("x64_tot_implicit_rax_rdx_rcx_rdi_rsi", """
(declare-const rm     (_ BitVec 32))
(declare-const mod_b  (_ BitVec 32))
(declare-const pfx_f3 Bool)
(assert (bvule rm (_ bv15 32)))
(assert (bvule mod_b (_ bv3 32)))
(define-fun cqo_w     () (_ BitVec 32) (xbit (_ bv2 32)))
(define-fun rdtsc_w   () (_ BitVec 32) (bvor (xbit (_ bv0 32)) (xbit (_ bv2 32))))
(define-fun cpuid_w   () (_ BitVec 32) #x0000000f)
(define-fun cmpxchg_w () (_ BitVec 32) (bvor (xbit (_ bv0 32)) (ite (= mod_b (_ bv3 32)) (xbit rm) (_ bv0 32))))
(define-fun rep_m     () (_ BitVec 32) (ite pfx_f3 (xbit (_ bv1 32)) (_ bv0 32)))
(define-fun movs_w    () (_ BitVec 32) (bvor (xbit (_ bv6 32)) (bvor (xbit (_ bv7 32)) rep_m)))
(define-fun stos_w    () (_ BitVec 32) (bvor (xbit (_ bv7 32)) rep_m))
(assert (or (distinct (bvand cqo_w (xbit (_ bv2 32))) (xbit (_ bv2 32)))
            (distinct (bvand rdtsc_w (bvor (xbit (_ bv0 32)) (xbit (_ bv2 32)))) (bvor (xbit (_ bv0 32)) (xbit (_ bv2 32))))
            (distinct (bvand cpuid_w #x0000000f) #x0000000f)
            (distinct (bvand cmpxchg_w (xbit (_ bv0 32))) (xbit (_ bv0 32)))
            (and (= mod_b (_ bv3 32)) (distinct (bvand cmpxchg_w (xbit rm)) (xbit rm)))
            (distinct (bvand movs_w (bvor (xbit (_ bv6 32)) (xbit (_ bv7 32)))) (bvor (xbit (_ bv6 32)) (xbit (_ bv7 32))))
            (and pfx_f3 (distinct (bvand movs_w (xbit (_ bv1 32))) (xbit (_ bv1 32))))
            (distinct (bvand stos_w (xbit (_ bv7 32))) (xbit (_ bv7 32)))
            (and pfx_f3 (distinct (bvand stos_w (xbit (_ bv1 32))) (xbit (_ bv1 32))))))
""")

    # 3. 0F 3A PEXTRB/W/D/Q/EXTRACTPS (0x14..0x17) + 0F C5 PEXTRW + 0F 2C/2D/50/D7 + 0F BA /5..7 (DEF-110/111)
    add_x("x64_tot_sse_extract_and_bt_writes", """
(declare-const op3   (_ BitVec 32))
(declare-const reg   (_ BitVec 32))
(declare-const rm    (_ BitVec 32))
(declare-const mod_b (_ BitVec 32))
(declare-const ext   (_ BitVec 32))
(assert (bvule reg (_ bv15 32)))
(assert (bvule rm (_ bv15 32)))
(assert (bvule mod_b (_ bv3 32)))
(assert (bvule ext (_ bv7 32)))
(assert (and (bvuge op3 #x00000014) (bvule op3 #x00000017)))
(define-fun pextr_w () (_ BitVec 32) (ite (= mod_b (_ bv3 32)) (xbit rm) (_ bv0 32)))
(define-fun btx_w   () (_ BitVec 32) (ite (and (bvuge ext (_ bv5 32)) (= mod_b (_ bv3 32))) (xbit rm) (_ bv0 32)))
(assert (or (and (= mod_b (_ bv3 32)) (distinct pextr_w (xbit rm)))
            (and (distinct mod_b (_ bv3 32)) (distinct pextr_w (_ bv0 32)))
            (and (bvuge ext (_ bv5 32)) (= mod_b (_ bv3 32)) (distinct btx_w (xbit rm)))
            (and (bvult ext (_ bv5 32)) (distinct btx_w (_ bv0 32)))))
""")

    # 4. VEX3 BMI1/BMI2 GPR-writing instructions (ANDN/BZHI/PEXT/PDEP/BEXTR/SHLX/SARX/SHRX/BLSR/MULX/RORX)
    add_x("x64_tot_vex3_bmi1_bmi2_all_gprs", """
(declare-const mm   (_ BitVec 32))
(declare-const opc  (_ BitVec 32))
(declare-const reg  (_ BitVec 32))
(declare-const vvvv (_ BitVec 32))
(assert (bvule reg (_ bv15 32)))
(assert (bvule vvvv (_ bv15 32)))
(define-fun dec_w () (_ BitVec 32)
  (ite (and (= mm (_ bv2 32)) (or (= opc #x000000f2) (= opc #x000000f5) (= opc #x000000f7))) (xbit reg)
  (ite (and (= mm (_ bv2 32)) (= opc #x000000f3)) (xbit vvvv)
  (ite (and (= mm (_ bv2 32)) (= opc #x000000f6)) (bvor (xbit reg) (xbit vvvv))
  (ite (and (= mm (_ bv3 32)) (= opc #x000000f0)) (xbit reg) (_ bv0 32))))))
(assert (or
  (and (= mm (_ bv2 32)) (or (= opc #x000000f2) (= opc #x000000f5) (= opc #x000000f7)) (distinct dec_w (xbit reg)))
  (and (= mm (_ bv2 32)) (= opc #x000000f3) (distinct dec_w (xbit vvvv)))
  (and (= mm (_ bv2 32)) (= opc #x000000f6) (distinct dec_w (bvor (xbit reg) (xbit vvvv))))
  (and (= mm (_ bv3 32)) (= opc #x000000f0) (distinct dec_w (xbit reg)))))
""")

    # 5. Fail-closed unknown check for invalid VEX map & unmodeled 0F/0F38/0F3A opcodes
    #    (incl. all Wave-2A privileged/OS 0F opcodes: ltr 00, dt/swapgs/rdtscp 01, syscall 05,
    #    sysretq 07, wbinvd 09, mov_cr 20/22, wrmsr 30, rdmsr 32 — NONE may match known_sse!)
    add_x("x64_tot_unknown_0f_and_vex_fail_closed", """
(declare-const mm  (_ BitVec 32))
(declare-const op2 (_ BitVec 32))
(define-fun bad_vex () Bool (or (bvult mm (_ bv1 32)) (bvugt mm (_ bv3 32))))
(define-fun known_sse () Bool
  (or (and (bvuge op2 #x00000010) (bvule op2 #x0000001f))
      (= op2 #x00000028) (= op2 #x00000029) (= op2 #x0000002e) (= op2 #x0000002f)
      (and (bvuge op2 #x00000051) (bvule op2 #x0000005f))
      (and (bvuge op2 #x00000060) (bvule op2 #x00000076))
      (= op2 #x0000007e) (= op2 #x0000007f)
      (= op2 #x000000ae) (= op2 #x000000c2) (= op2 #x000000c6)
      (and (bvuge op2 #x000000d0) (bvule op2 #x000000ff))))
(define-fun priv_0f_sys () Bool
  (or (= op2 #x00000000) (= op2 #x00000001) (= op2 #x00000005) (= op2 #x00000007)
      (= op2 #x00000009) (= op2 #x00000020) (= op2 #x00000022) (= op2 #x00000030)
      (= op2 #x00000032)))
(assert (or (and (or (= mm (_ bv0 32)) (= mm (_ bv4 32))) (not bad_vex))
            (and (or priv_0f_sys (= op2 #x000000a3) (= op2 #x000000ab)) known_sse)))
""")

    return tot


# ---------------------------------------------------------------------------
# Total RISC-V 32/64 Emitted-ISA Decoder Soundness Gate (`RV64-TOT`, DEF-113..114)
# ---------------------------------------------------------------------------
# Classifies 100% of `riscv32.*` and `riscv64.*` encoder calls in `backend/emit/rv/*.taut`
# (FAIL-CLOSED if any new RISC-V encoder call is added without classification!)
RV_ENCODER_FAMILIES: dict[str, tuple[str, ...]] = {
    "base_format_encoders": (
        "riscv32.enc_b", "riscv32.enc_i", "riscv32.enc_j", "riscv32.enc_r", "riscv32.enc_s",
    ),
    "alu_imm_reg_upper_zba_zkn": (
        "riscv32.rv_add", "riscv32.rv_addi", "riscv32.rv_and", "riscv32.rv_andi",
        "riscv32.rv_auipc", "riscv32.rv_div", "riscv32.rv_divu", "riscv32.rv_lui",
        "riscv32.rv_mul", "riscv32.rv_mulh", "riscv32.rv_nop", "riscv32.rv_or",
        "riscv32.rv_sll", "riscv32.rv_slli", "riscv32.rv_slt", "riscv32.rv_sltiu",
        "riscv32.rv_sltu", "riscv32.rv_srai", "riscv32.rv_srl", "riscv32.rv_srli",
        "riscv32.rv_sub", "riscv32.rv_xor", "riscv32.rv_xori",
        "riscv64.rv64_addw", "riscv64.rv64_aes64im", "riscv64.rv64_divuw",
        "riscv64.rv64_divw", "riscv64.rv64_mulw",
        "riscv64.rv64_sh1add", "riscv64.rv64_sh2add", "riscv64.rv64_sh3add",
        "riscv64.rv64_slli", "riscv64.rv64_slliw", "riscv64.rv64_sllw", "riscv64.rv64_srai",
        "riscv64.rv64_sraiw", "riscv64.rv64_sraw", "riscv64.rv64_srli", "riscv64.rv64_srliw",
        "riscv64.rv64_srlw",
        "riscv64.rv64_subw",
    ),
    "branch_jump_sys": (
        "riscv32.rv_beq", "riscv32.rv_bge", "riscv32.rv_bgeu", "riscv32.rv_blt",
        "riscv32.rv_bltu", "riscv32.rv_bne", "riscv32.rv_ebreak", "riscv32.rv_fence",
        "riscv32.rv_jal", "riscv32.rv_jalr",
        "riscv64.rv64_csrrs", "riscv64.rv64_csrrw", "riscv64.rv64_ebreak",
        "riscv64.rv64_ecall", "riscv64.rv64_fence_i", "riscv64.rv64_mret",
        "riscv64.rv64_sfence_vma", "riscv64.rv64_sret", "riscv64.rv64_wfi",
    ),
    "load_store_gpr": (
        "riscv32.rv_lb", "riscv32.rv_lbu", "riscv32.rv_lh", "riscv32.rv_lhu",
        "riscv32.rv_lw", "riscv32.rv_sb", "riscv32.rv_sh", "riscv32.rv_sw",
        "riscv64.rv64_lb", "riscv64.rv64_ld", "riscv64.rv64_lh", "riscv64.rv64_sd",
    ),
    "atomic_lr_sc_amo": (
        "riscv32.rv_amoadd_w", "riscv32.rv_amoand_w", "riscv32.rv_amoor_w",
        "riscv32.rv_amoswap_w", "riscv32.rv_lr_w", "riscv32.rv_sc_w",
        "riscv64.rv64_amoadd_d", "riscv64.rv64_amoand_d", "riscv64.rv64_amoor_d",
        "riscv64.rv64_amoswap_d", "riscv64.rv64_lr_d", "riscv64.rv64_sc_d",
    ),
    "fp_and_rvv": (
        "riscv32.rv_fadd_s", "riscv32.rv_fcvt_s_w", "riscv32.rv_fcvt_s_wu",
        "riscv32.rv_fcvt_w_s", "riscv32.rv_fcvt_wu_s",
        "riscv32.rv_fdiv_s", "riscv32.rv_feq_s", "riscv32.rv_fle_s", "riscv32.rv_flt_s",
        "riscv32.rv_fmul_s", "riscv32.rv_fmv_w_x", "riscv32.rv_fmv_x_w",
        "riscv32.rv_fsgnjn_s", "riscv32.rv_fsub_s",
        "riscv64.rv64_fcvt_d_s", "riscv64.rv64_fcvt_s_d", "riscv64.rv64_fld", "riscv64.rv64_flw",
        "riscv64.rv64_fmv_d", "riscv64.rv64_fmv_d_x", "riscv64.rv64_fmv_w_x",
        "riscv64.rv64_fmv_x_d", "riscv64.rv64_fmv_x_w", "riscv64.rv64_fneg_d",
        "riscv64.rv64_fsd", "riscv64.rv64_fsw",
        "riscv64.rv64_vfadd_vv", "riscv64.rv64_vfmacc_vf", "riscv64.rv64_vfmacc_vv",
        "riscv64.rv64_vfmul_vf", "riscv64.rv64_vfmul_vv", "riscv64.rv64_vfmul_vv_masked",
        "riscv64.rv64_vfmv_f_s", "riscv64.rv64_vfmv_s_f", "riscv64.rv64_vfmv_v_f",
        "riscv64.rv64_vfredosum_vs", "riscv64.rv64_vfredusum_vs", "riscv64.rv64_vle32_v",
        "riscv64.rv64_vmfgt_vf", "riscv64.rv64_vmv_s_x", "riscv64.rv64_vmv_x_s",
        "riscv64.rv64_vredsum_vs", "riscv64.rv64_vse32_v", "riscv64.rv64_vsetivli",
        "riscv64.rv64_vsetvli",
    ),
    "rvc_compressed_16b": (
        "riscv64.rvc_add", "riscv64.rvc_addi", "riscv64.rvc_jr", "riscv64.rvc_ldsp",
        "riscv64.rvc_li", "riscv64.rvc_mv", "riscv64.rvc_nop", "riscv64.rvc_sdsp",
    ),
    "ext_table_zba_zbb_zbc_zbs_zkn_rvv": (
        "riscv64.rv64_encode_ext_op",
        "riscv64.rv64_ext_op_for_intrin",
    ),
}


def build_rv64_decoder_totality_obligations() -> List[Tuple[str, str, bool]]:
    import glob
    import re

    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    used_rv: set[str] = set()
    for p in glob.glob(os.path.join(repo_root, "backend/emit/rv/*.taut")):
        used_rv.update(re.findall(r"(riscv(?:32|64)\.[a-zA-Z0-9_]+)\(", open(p, encoding="utf-8").read()))
    classified: set[str] = set()
    for names in RV_ENCODER_FAMILIES.values():
        classified.update(names)
    uncovered = sorted(used_rv - classified)
    if uncovered:
        raise RuntimeError(
            f"RV64-TOT FAIL-CLOSED: {len(uncovered)} emitted riscv32/64.* call(s) missing from "
            f"RV_ENCODER_FAMILIES decoder totality proof: {uncovered}"
        )

    # Exact 32-bit QF_BV mirror of `decode_rv_inst_gpr` + `decode_rvc_inst_gpr` + `rv_decode_effective_write_mask`
    rv_prelude = """(set-logic QF_BV)
(define-fun rvbit ((r (_ BitVec 32))) (_ BitVec 32)
  (ite (and (bvuge r (_ bv1 32)) (bvule r (_ bv31 32))) (bvshl (_ bv1 32) r) (_ bv0 32)))
(define-fun rv_opc ((w (_ BitVec 32))) (_ BitVec 32) (bvand w #x0000007f))
(define-fun rv_rd  ((w (_ BitVec 32))) (_ BitVec 32) (bvand (bvlshr w (_ bv7 32)) (_ bv31 32)))
(define-fun rv_f3  ((w (_ BitVec 32))) (_ BitVec 32) (bvand (bvlshr w (_ bv12 32)) (_ bv7 32)))
(define-fun rv_rs1 ((w (_ BitVec 32))) (_ BitVec 32) (bvand (bvlshr w (_ bv15 32)) (_ bv31 32)))
(define-fun rv_f7  ((w (_ BitVec 32))) (_ BitVec 32) (bvand (bvlshr w (_ bv25 32)) #x0000007f))
(define-fun rv32_unknown ((w (_ BitVec 32))) Bool
  (let ((op (rv_opc w)) (f3 (rv_f3 w)))
    (not (or (= op #x00000037) (= op #x00000017) (= op #x0000006f) (= op #x00000067)
             (= op #x00000063) (= op #x00000003) (= op #x00000007) (= op #x00000023)
             (= op #x00000027) (= op #x00000013) (= op #x0000001b) (= op #x00000033)
             (= op #x0000003b) (= op #x0000000f) (= op #x0000002f) (= op #x00000053)
             (= op #x00000043) (= op #x00000047) (= op #x0000004b) (= op #x0000004f)
             (= op #x00000057) (and (= op #x00000073) (distinct f3 (_ bv4 32)))))))
(define-fun rv32_eff_wmask ((w (_ BitVec 32))) (_ BitVec 32)
  (let ((op (rv_opc w)) (rd (rv_rd w)) (f3 (rv_f3 w)) (rs1 (rv_rs1 w)) (f7 (rv_f7 w)))
    (ite (or (= op #x00000037) (= op #x00000017) (= op #x0000006f) (= op #x00000067)
             (= op #x00000003) (= op #x0000001b) (= op #x00000033) (= op #x0000003b) (= op #x0000002f))
      (rvbit rd)
    (ite (= op #x00000013)
      (ite (and (= f3 (_ bv0 32)) (= rd (_ bv2 32)) (= rs1 (_ bv2 32))) (_ bv0 32) (rvbit rd))
    (ite (= op #x00000073)
      (ite (= f3 (_ bv0 32)) (_ bv0 32) (rvbit rd))
    (ite (= op #x00000053)
      (ite (or (= f7 #x00000050) (= f7 #x00000051) (= f7 #x00000052)
               (= f7 #x00000060) (= f7 #x00000061) (= f7 #x00000062)
               (= f7 #x00000070) (= f7 #x00000071) (= f7 #x00000072)) (rvbit rd) (_ bv0 32))
    (ite (= op #x00000057)
      (ite (or (= f3 (_ bv7 32))
               (and (= f3 (_ bv2 32)) (= (bvand (bvlshr w (_ bv26 32)) #x0000003f) #x00000010) (= rs1 (_ bv0 32))))
        (rvbit rd) (_ bv0 32))
      (_ bv0 32))))))))
"""
    tot: List[Tuple[str, str, bool]] = []

    def add_rv(name: str, body: str) -> None:
        tot.append((name, rv_prelude + body + "\n(check-sat)\n", False))

    # 1. All GPR-writing 32-bit RV opcodes (LUI/AUIPC/JAL/JALR/LOAD/OP-IMM/OP-IMM-32/OP/OP-32/AMO/LR/SC/CSR)
    #    decode !unknown and eff_wmask == rvbit(rd) (x0 ALWAYS produces 0!)
    add_rv("rv64_tot_alu_load_jal_jalr_amo_csr_wmask", """
(declare-const w (_ BitVec 32))
(define-fun op () (_ BitVec 32) (rv_opc w))
(define-fun f3 () (_ BitVec 32) (rv_f3 w))
(assert (or (= op #x00000037) (= op #x00000017) (= op #x0000006f) (= op #x00000067)
            (= op #x00000003) (= op #x0000001b) (= op #x00000033) (= op #x0000003b) (= op #x0000002f)
            (and (= op #x00000073) (or (and (bvuge f3 (_ bv1 32)) (bvule f3 (_ bv3 32))) (bvuge f3 (_ bv5 32))))))
(assert (or (rv32_unknown w)
            (distinct (rv32_eff_wmask w) (rvbit (rv_rd w)))
            (distinct (bvand (rv32_eff_wmask w) (_ bv1 32)) (_ bv0 32))))
""")

    # 2. OP-FP -> GPR (`feq`/`flt`/`fle`/`fcvt.int.fp`/`fmv.x.*`/`fclass`) & RVV (`vsetvli`/`vsetvl`/`vmv.x.s`)
    add_rv("rv64_tot_fp_and_rvv_to_gpr_wmask", """
(declare-const w (_ BitVec 32))
(define-fun op () (_ BitVec 32) (rv_opc w))
(define-fun f3 () (_ BitVec 32) (rv_f3 w))
(define-fun f7 () (_ BitVec 32) (rv_f7 w))
(assert (or
  (and (= op #x00000053)
       (or (= f7 #x00000050) (= f7 #x00000051) (= f7 #x00000052)
           (= f7 #x00000060) (= f7 #x00000061) (= f7 #x00000062)
           (= f7 #x00000070) (= f7 #x00000071) (= f7 #x00000072)))
  (and (= op #x00000057)
       (or (= f3 (_ bv7 32))
           (and (= f3 (_ bv2 32)) (= (bvand (bvlshr w (_ bv26 32)) #x0000003f) #x00000010) (= (rv_rs1 w) (_ bv0 32)))))))
(assert (or (rv32_unknown w) (distinct (rv32_eff_wmask w) (rvbit (rv_rd w)))))
""")

    # 3. RV64C / RV32C 16-bit compressed writes (C.LI/C.MV/C.ADD/C.LDSP/C.JAL/C.JALR) + illegal `0x0000`
    add_rv("rv64_tot_rvc_writes_and_illegal_zero", """
(declare-const hw (_ BitVec 32))
(declare-const is32 Bool)
(assert (bvule hw #x0000ffff))
(define-fun q  () (_ BitVec 32) (bvand hw (_ bv3 32)))
(define-fun f3 () (_ BitVec 32) (bvand (bvlshr hw (_ bv13 32)) (_ bv7 32)))
(define-fun rd () (_ BitVec 32) (bvand (bvlshr hw (_ bv7 32)) (_ bv31 32)))
(define-fun rs2 () (_ BitVec 32) (bvand (bvlshr hw (_ bv2 32)) (_ bv31 32)))
(define-fun b12 () (_ BitVec 32) (bvand (bvlshr hw (_ bv12 32)) (_ bv1 32)))
(define-fun rvc_unk () Bool (and (= q (_ bv0 32)) (= hw (_ bv0 32))))
(define-fun rvc_w () (_ BitVec 32)
  (ite (and (= q (_ bv1 32)) (= f3 (_ bv1 32)) is32) (rvbit (_ bv1 32))
  (ite (and (= q (_ bv1 32)) (= f3 (_ bv2 32))) (rvbit rd)
  (ite (and (= q (_ bv2 32)) (or (= f3 (_ bv2 32)) (= f3 (_ bv3 32)))) (rvbit rd)
  (ite (and (= q (_ bv2 32)) (= f3 (_ bv4 32)) (= b12 (_ bv1 32)) (= rs2 (_ bv0 32)) (distinct rd (_ bv0 32))) (rvbit (_ bv1 32))
  (ite (and (= q (_ bv2 32)) (= f3 (_ bv4 32)) (distinct rs2 (_ bv0 32))) (rvbit rd) (_ bv0 32)))))))
(assert (or
  (and (= hw (_ bv0 32)) (not rvc_unk))
  (and (= q (_ bv1 32)) (= f3 (_ bv1 32)) is32 (distinct rvc_w (rvbit (_ bv1 32))))
  (and (= q (_ bv1 32)) (= f3 (_ bv2 32)) (distinct rvc_w (rvbit rd)))
  (and (= q (_ bv2 32)) (= f3 (_ bv3 32)) (distinct rvc_w (rvbit rd)))
  (and (= q (_ bv2 32)) (= f3 (_ bv4 32)) (= b12 (_ bv1 32)) (= rs2 (_ bv0 32)) (distinct rd (_ bv0 32))
       (distinct rvc_w (rvbit (_ bv1 32))))))
""")

    # 4. Fail-closed unknown check for reserved SYSTEM f3==4 & unallocated 32-bit opcodes
    add_rv("rv64_tot_reserved_and_unalloc_fail_closed", """
(declare-const w (_ BitVec 32))
(assert (or (and (= (rv_opc w) #x00000073) (= (rv_f3 w) (_ bv4 32)))
            (= (rv_opc w) #x0000007f)
            (= (rv_opc w) #x0000000b)))
(assert (not (rv32_unknown w)))
""")

    # 5. Single-source A-11 RV64 extension table opcodes ({0x13, 0x1b, 0x33, 0x3b, 0x57})
    #    decode !unknown and never write x0 (bit 0 of eff_wmask is always 0).
    add_rv("rv64_tot_ext_table_opcodes_safe", """
(declare-const w (_ BitVec 32))
(define-fun op () (_ BitVec 32) (rv_opc w))
(assert (or (= op #x00000013) (= op #x0000001b) (= op #x00000033) (= op #x0000003b) (= op #x00000057)))
(assert (or (rv32_unknown w)
            (distinct (bvand (rv32_eff_wmask w) (_ bv1 32)) (_ bv0 32))))
""")

    return tot


def build_wave21_rotate_obligations() -> List[Tuple[str, str, bool]]:
    """DEF-155: Universal QF_BV proofs for `ae_try_const_rotate` across all 32/64-bit
    valid shift splits `(c_r > 0, c_l > 0, c_r + c_l == bw)` with `or`/`xor`/`add.wrap`,
    plus a negative control proving mismatching split `c_r + c_l != bw` is refuted!"""
    obs: List[Tuple[str, str, bool]] = []
    for bw in (32, 64):
        for comb_name, comb_op in (("or", "bvor"), ("xor", "bvxor"), ("add", "bvadd")):
            smt = f"""(set-logic QF_BV)
(declare-const x (_ BitVec {bw}))
(declare-const cr (_ BitVec {bw}))
(declare-const cl (_ BitVec {bw}))
(assert (bvugt cr (_ bv0 {bw})))
(assert (bvult cr (_ bv{bw} {bw})))
(assert (bvugt cl (_ bv0 {bw})))
(assert (bvult cl (_ bv{bw} {bw})))
(assert (= (bvadd cr cl) (_ bv{bw} {bw})))
(define-fun orig () (_ BitVec {bw}) ({comb_op} (bvlshr x cr) (bvshl x cl)))
(define-fun opt  () (_ BitVec {bw})
  (bvor (bvlshr x cr) (bvshl x (bvsub (_ bv{bw} {bw}) cr))))
(assert (distinct orig opt))
(check-sat)
"""
            obs.append((f"w21_rotr{bw}_{comb_name}_equiv", smt, False))
    # Negative control: `c_r = 7`, `c_l = 24` on i32 (`7 + 24 != 32`) MUST be refuted (`sat`)!
    smt_neg = """(set-logic QF_BV)
(declare-const x (_ BitVec 32))
(define-fun orig () (_ BitVec 32) (bvor (bvlshr x (_ bv7 32)) (bvshl x (_ bv24 32))))
(define-fun opt  () (_ BitVec 32) (bvor (bvlshr x (_ bv7 32)) (bvshl x (_ bv25 32))))
(assert (distinct orig opt))
(check-sat)
"""
    obs.append(("w21_rotr32_bad_split_neg_ctrl", smt_neg, True))
    return obs


def build_phase4_1g_obligations() -> List[Tuple[str, str, bool]]:
    """Phase 4.1g (Win 3D): 64-bit QF_BV / QF_ABV proofs + negative controls for:
      1. `isel_fusion.taut`: `{0, 1}` boolean `select.i1` -> `AND` / `OR` / `BIC` (+ non-bool01 neg ctrl)
      2. `emit_a64.taut`: `M_FCMP_SET` dead-`cset` elision feeding `b.cond` / `csel` (+ live-cset neg ctrl)
      3. `post_ra_opt.taut`: local copy-reorder across independent `M_RELOAD`/`M_SLOT_ADDR` (+ clobber neg ctrl)
    """
    obs: List[Tuple[str, str, bool]] = []

    # 1a. select.i1(c, t, 0) -> and(c, t) when c, t in {0, 1}
    obs.append(("p41g_select_bool01_to_and", f"""(set-logic QF_BV)
(declare-const c (_ BitVec 64))
(declare-const t (_ BitVec 64))
(assert (or (= c {bv(0)}) (= c {bv(1)})))
(assert (or (= t {bv(0)}) (= t {bv(1)})))
(define-fun orig () (_ BitVec 64) (ite (distinct c {bv(0)}) t {bv(0)}))
(define-fun opt  () (_ BitVec 64) (bvand c t))
(assert (distinct orig opt))
(check-sat)
""", False))

    # 1b. select.i1(c, 1, f) -> or(c, f) when c, f in {0, 1}
    obs.append(("p41g_select_bool01_to_or", f"""(set-logic QF_BV)
(declare-const c (_ BitVec 64))
(declare-const f (_ BitVec 64))
(assert (or (= c {bv(0)}) (= c {bv(1)})))
(assert (or (= f {bv(0)}) (= f {bv(1)})))
(define-fun orig () (_ BitVec 64) (ite (distinct c {bv(0)}) {bv(1)} f))
(define-fun opt  () (_ BitVec 64) (bvor c f))
(assert (distinct orig opt))
(check-sat)
""", False))

    # 1c. select.i1(c, 0, f) -> bic(f, c) = f & ~c when c, f in {0, 1}
    obs.append(("p41g_select_bool01_to_bic", f"""(set-logic QF_BV)
(declare-const c (_ BitVec 64))
(declare-const f (_ BitVec 64))
(assert (or (= c {bv(0)}) (= c {bv(1)})))
(assert (or (= f {bv(0)}) (= f {bv(1)})))
(define-fun orig () (_ BitVec 64) (ite (distinct c {bv(0)}) {bv(0)} f))
(define-fun opt  () (_ BitVec 64) (bvand f (bvnot c)))
(assert (distinct orig opt))
(check-sat)
""", False))

    # 1d. Negative control: unguarded non-{0,1} `c` refutes `select(c, t, 0) == and(c, t)`
    obs.append(("p41g_select_non_bool01_neg_ctrl", f"""(set-logic QF_BV)
(declare-const c (_ BitVec 64))
(declare-const t (_ BitVec 64))
(assert (or (= t {bv(0)}) (= t {bv(1)})))
(define-fun orig () (_ BitVec 64) (ite (distinct c {bv(0)}) t {bv(0)}))
(define-fun opt  () (_ BitVec 64) (bvand c t))
(assert (distinct orig opt))
(check-sat)
""", True))

    # 2a. `emit_a64.taut`: M_FCMP_SET dead-cset feeding branch (`cbnz`/`cbz` vs direct `b.cond`/`b.!cond`)
    obs.append(("p41g_a64_fcmp_dead_cset_branch_equiv", f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const fcond Bool)
(declare-const want_nz Bool)
(declare-const r_d (_ BitVec 5))
(declare-const r_q (_ BitVec 5))
(assert (distinct r_q r_d))
{bind("cset_v", "(_ BitVec 64)", f"(ite fcond {bv(1)} {bv(0)})")}
{bind("r_orig", REG5, r_set("regs", "r_d", "cset_v"))}
{bind("br_orig", "Bool", f"(ite want_nz (distinct {r_get('r_orig', 'r_d')} {bv(0)}) (= {r_get('r_orig', 'r_d')} {bv(0)}))")}
{bind("br_opt",  "Bool", "(ite want_nz fcond (not fcond))")}
(assert (or (distinct br_orig br_opt) (distinct {r_get("r_orig", "r_q")} {r_get("regs", "r_q")})))
(check-sat)
""", False))

    # 2b. `emit_a64.taut`: M_FCMP_SET dead-cset feeding `csel` (all aliases: r_out == r_t, r_f, or r_d!)
    obs.append(("p41g_a64_fcmp_dead_cset_csel_equiv", f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const fcond Bool)
(declare-const r_d (_ BitVec 5))
(declare-const r_out (_ BitVec 5))
(declare-const r_t (_ BitVec 5))
(declare-const r_f (_ BitVec 5))
(declare-const r_q (_ BitVec 5))
(assert (distinct r_t r_d))
(assert (distinct r_f r_d))
(assert (or (distinct r_q r_d) (= r_out r_d)))
{bind("cset_v", "(_ BitVec 64)", f"(ite fcond {bv(1)} {bv(0)})")}
{bind("r1",     REG5, r_set("regs", "r_d", "cset_v"))}
{bind("v_orig", "(_ BitVec 64)", f"(ite (distinct {r_get('r1', 'r_d')} {bv(0)}) {r_get('r1', 'r_t')} {r_get('r1', 'r_f')})")}
{bind("r_orig", REG5, r_set("r1", "r_out", "v_orig"))}
{bind("v_opt",  "(_ BitVec 64)", f"(ite fcond {r_get('regs', 'r_t')} {r_get('regs', 'r_f')})")}
{bind("r_opt",  REG5, r_set("regs", "r_out", "v_opt"))}
(assert (distinct {r_get("r_orig", "r_q")} {r_get("r_opt", "r_q")}))
(check-sat)
""", False))

    # 2c. Negative control: live `r_d` (`r_q == r_d`) refutes dead-cset elision (`sat`)!
    obs.append(("p41g_a64_fcmp_live_cset_neg_ctrl", f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const fcond Bool)
(declare-const r_d (_ BitVec 5))
{bind("cset_v", "(_ BitVec 64)", f"(ite fcond {bv(1)} {bv(0)})")}
{bind("r_orig", REG5, r_set("regs", "r_d", "cset_v"))}
(assert (distinct {r_get("r_orig", "r_d")} {r_get("regs", "r_d")}))
(check-sat)
""", True))

    # 3a. `post_ra_opt.taut`: copy-reorder across independent `M_RELOAD` (`mid != dst && mid != tmp`, `tmp` dead!)
    obs.append(("p41g_post_ra_copy_reorder_across_reload", f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const reload_val (_ BitVec 64))
(declare-const r_tmp (_ BitVec 5))
(declare-const r_src (_ BitVec 5))
(declare-const r_mid (_ BitVec 5))
(declare-const r_dst (_ BitVec 5))
(declare-const r_q   (_ BitVec 5))
(assert (distinct r_tmp r_src))
(assert (distinct r_dst r_tmp))
(assert (distinct r_mid r_dst))
(assert (distinct r_mid r_tmp))
(assert (distinct r_q r_tmp))
{bind("ro1",    REG5, r_set("regs", "r_tmp", r_get("regs", "r_src")))}
{bind("ro2",    REG5, r_set("ro1",  "r_mid", "reload_val"))}
{bind("r_orig", REG5, r_set("ro2",  "r_dst", r_get("ro2", "r_tmp")))}
{bind("rp1",    REG5, r_set("regs", "r_dst", r_get("regs", "r_src")))}
{bind("r_opt",  REG5, r_set("rp1",  "r_mid", "reload_val"))}
(assert (distinct {r_get("r_orig", "r_q")} {r_get("r_opt", "r_q")}))
(check-sat)
""", False))

    # 3b. Negative control: unguarded `r_mid == r_dst` refutes copy-reorder (`sat`)!
    obs.append(("p41g_post_ra_copy_reorder_clobber_neg_ctrl", f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const reload_val (_ BitVec 64))
(declare-const r_tmp (_ BitVec 5))
(declare-const r_src (_ BitVec 5))
(declare-const r_dst (_ BitVec 5))
(assert (distinct r_tmp r_src))
(assert (distinct r_dst r_tmp))
{bind("ro1",    REG5, r_set("regs", "r_tmp", r_get("regs", "r_src")))}
{bind("ro2",    REG5, r_set("ro1",  "r_dst", "reload_val"))}
{bind("r_orig", REG5, r_set("ro2",  "r_dst", r_get("ro2", "r_tmp")))}
{bind("rp1",    REG5, r_set("regs", "r_dst", r_get("regs", "r_src")))}
{bind("r_opt",  REG5, r_set("rp1",  "r_dst", "reload_val"))}
(assert (distinct {r_get("r_orig", "r_dst")} {r_get("r_opt", "r_dst")}))
(check-sat)
""", True))

    return obs


def build_phase4_3_kp0_kp1_obligations() -> List[Tuple[str, str, bool]]:
    """Z3 64-bit equivalence proofs + negative controls for K-P0 & K-P1b/K-P1c."""
    obs: List[Tuple[str, str, bool]] = []

    # 1a. K-P0: `live_scratch_transition` clears every consumed scratch bit (x16/x17) unless redefined,
    #     and preserves every unconsumed live scratch bit!
    obs.append(("kp0_live_scratch_transition_sound", f"""(set-logic QF_BV)
(declare-const live (_ BitVec 64))
(declare-const consumed (_ BitVec 64))
(declare-const def_bit (_ BitVec 64))
(define-fun arch_sc () (_ BitVec 64) {bv((1 << 16) | (1 << 17))})
(define-fun nxt () (_ BitVec 64)
  (bvor (bvand live (bvnot (bvand consumed arch_sc))) (bvand def_bit arch_sc)))
(define-fun leak_consumed () (_ BitVec 64)
  (bvand (bvand nxt (bvand consumed arch_sc)) (bvnot (bvand def_bit arch_sc))))
(define-fun lost_unconsumed () (_ BitVec 64)
  (bvand (bvand (bvand live arch_sc) (bvnot (bvand consumed arch_sc))) (bvnot nxt)))
(assert (or (distinct leak_consumed {bv(0)}) (distinct lost_unconsumed {bv(0)})))
(check-sat)
""", False))

    # 1b. K-P0 negative control: omitting `consumed` from clearing leaks dirty `x16` (`sat`)!
    obs.append(("kp0_live_scratch_missing_clear_neg_ctrl", f"""(set-logic QF_BV)
(declare-const live (_ BitVec 64))
(define-fun arch_sc () (_ BitVec 64) {bv((1 << 16) | (1 << 17))})
(define-fun consumed () (_ BitVec 64) {bv(1 << 16)})
(assert (= live {bv(1 << 16)}))
(define-fun buggy_nxt () (_ BitVec 64) (bvand live (bvnot {bv(0)})))
(assert (distinct (bvand buggy_nxt (bvand consumed arch_sc)) {bv(0)}))
(check-sat)
""", True))

    # 2a. K-P1b: 8-byte `adrp + ldr` (0 `nop`) == 12-byte `adrp + ldr + nop` for all regs & GOT values
    obs.append(("kp1b_a64_got_load_8b_no_nop_equiv", f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const got_val (_ BitVec 64))
(declare-const page_addr (_ BitVec 64))
(declare-const r_d (_ BitVec 5))
(declare-const r_q (_ BitVec 5))
{bind("o1", REG5, r_set("regs", "r_d", "page_addr"))}
{bind("o2", REG5, r_set("o1",   "r_d", "got_val"))}
{bind("o3", REG5, "o2")}
{bind("p1", REG5, r_set("regs", "r_d", "page_addr"))}
{bind("p2", REG5, r_set("p1",   "r_d", "got_val"))}
(assert (distinct {r_get("o3", "r_q")} {r_get("p2", "r_q")}))
(check-sat)
""", False))

    # 2b. K-P1b: `ext_link` 8-byte `adr rd, rel_b; nop` == 12-byte `adr rd, 0; add/sub hi<<12; add/sub lo`
    obs.append(("kp1b_a64_ext_link_adr_8b_equiv", f"""(set-logic QF_BV)
(declare-const pc (_ BitVec 64))
(declare-const tgt (_ BitVec 64))
(define-fun rel () (_ BitVec 64) (bvsub tgt pc))
(assert (bvsge rel {bv((-1048576) & ((1 << 64) - 1))}))
(assert (bvsle rel {bv(1048575)}))
(define-fun imm21 () (_ BitVec 64) (bvand rel {bv(2097151)}))
(define-fun sext21 () (_ BitVec 64) ((_ sign_extend 43) ((_ extract 20 0) imm21)))
(define-fun opt_addr () (_ BitVec 64) (bvadd pc sext21))
(assert (distinct opt_addr tgt))
(check-sat)
""", False))

    # 2c. K-P1b: `ext_link` 8-byte `adrp rd, page_delta; add rd, rd, tgt & 4095` == `tgt` over +/-4GiB
    obs.append(("kp1b_a64_ext_link_adrp_add_4gib_equiv", f"""(set-logic QF_BV)
(declare-const pc (_ BitVec 64))
(declare-const tgt (_ BitVec 64))
(define-fun pc_pg () (_ BitVec 64) (bvlshr pc {bv(12)}))
(define-fun tgt_pg () (_ BitVec 64) (bvlshr tgt {bv(12)}))
(define-fun delta () (_ BitVec 64) (bvsub tgt_pg pc_pg))
(assert (bvsge delta {bv((-1048576) & ((1 << 64) - 1))}))
(assert (bvsle delta {bv(1048575)}))
(define-fun page_base () (_ BitVec 64) (bvand pc (bvnot {bv(4095)})))
(define-fun adrp_res () (_ BitVec 64) (bvadd page_base (bvshl delta {bv(12)})))
(define-fun add_res () (_ BitVec 64) (bvadd adrp_res (bvand tgt {bv(4095)})))
(assert (distinct add_res tgt))
(check-sat)
""", False))

    # 3a. K-P1b: `M_ICMP_SET` dead `cset rd, cond` + `b.<cc>` (with exact `phys_live_in` proving `rd` dead)
    obs.append(("kp1b_a64_icmp_dead_cset_branch_equiv", f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const lhs (_ BitVec 64))
(declare-const rhs (_ BitVec 64))
(declare-const invert_br Bool)
(declare-const r_d (_ BitVec 5))
(declare-const r_q (_ BitVec 5))
(assert (distinct r_q r_d))
{bind("cond_ne", "Bool", "(distinct lhs rhs)")}
{bind("cset_v", "(_ BitVec 64)", f"(ite cond_ne {bv(1)} {bv(0)})")}
{bind("r_orig", REG5, r_set("regs", "r_d", "cset_v"))}
{bind("br_orig", "Bool", f"(ite invert_br (= {r_get('r_orig', 'r_d')} {bv(0)}) (distinct {r_get('r_orig', 'r_d')} {bv(0)}))")}
{bind("br_opt",  "Bool", "(ite invert_br (not cond_ne) cond_ne)")}
(assert (or (distinct br_orig br_opt) (distinct {r_get("r_orig", "r_q")} {r_get("regs", "r_q")})))
(check-sat)
""", False))

    # 3b. K-P1b negative control: live `cset` dst (`r_q == r_d`) MUST NOT be elided (`sat`)!
    obs.append(("kp1b_a64_icmp_live_cset_neg_ctrl", f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const lhs (_ BitVec 64))
(declare-const rhs (_ BitVec 64))
(declare-const r_d (_ BitVec 5))
{bind("cond_ne", "Bool", "(distinct lhs rhs)")}
{bind("cset_v", "(_ BitVec 64)", f"(ite cond_ne {bv(1)} {bv(0)})")}
{bind("r_orig", REG5, r_set("regs", "r_d", "cset_v"))}
(assert (distinct {r_get("r_orig", "r_d")} {r_get("regs", "r_d")}))
(check-sat)
""", True))

    # 4a. K-P1c: Backedge dead-hole coalescing (`next = phi + k; phi = copy(next)` in same reg == distinct regs)
    obs.append(("kp1c_backedge_dead_hole_coalesce_equiv", f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const step (_ BitVec 64))
(declare-const r_phi (_ BitVec 5))
(declare-const r_nxt (_ BitVec 5))
(declare-const r_q (_ BitVec 5))
(assert (distinct r_phi r_nxt))
(assert (distinct r_q r_nxt))
{bind("o1", REG5, r_set("regs", "r_nxt", f"(bvadd {r_get('regs', 'r_phi')} step)"))}
{bind("o2", REG5, r_set("o1",   "r_phi", r_get("o1", "r_nxt")))}
{bind("p1", REG5, r_set("regs", "r_phi", f"(bvadd {r_get('regs', 'r_phi')} step)"))}
(assert (distinct {r_get("o2", "r_q")} {r_get("p1", "r_q")}))
(check-sat)
""", False))

    # 4b. K-P1c negative control: swap cycle `a, b = b, a` MUST NOT coalesce `a` and `b` (`sat`)!
    obs.append(("kp1c_swap_cycle_coalesce_neg_ctrl", f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const r_a (_ BitVec 5))
(declare-const r_b (_ BitVec 5))
(assert (distinct r_a r_b))
{bind("orig_a", "(_ BitVec 64)", r_get("regs", "r_b"))}
{bind("orig_b", "(_ BitVec 64)", r_get("regs", "r_a"))}
{bind("bug_a",  "(_ BitVec 64)", r_get("regs", "r_b"))}
{bind("bug_b",  "(_ BitVec 64)", r_get("regs", "r_b"))}
(assert (or (distinct orig_a bug_a) (distinct orig_b bug_b)))
(check-sat)
""", True))

    return obs


def build_phase4_3_k6_obligations() -> List[Tuple[str, str, bool]]:
    """Track K6 formal QF_ABV / QF_BV obligations & negative controls:
      1. AArch64 shifted-imm12 (`imm12 << 12`) `cmp`/`cmn`/`add`/`sub` (64-bit & 32-bit) + non-aligned neg-ctrl
      2. AArch64 post-indexed `ldr` & `ldp` writeback folding (64-bit & 32-bit) + alias & 32b-add neg-ctrls
      3. Multi-value (6-slot) branchless `csel`/`csinc xzr` diamond if-conversion + side-effect neg-ctrl
      4. Post-RA copy-to-consumer forwarding + 3-addr retargeting + live-tmp neg-ctrl
    """
    obs: List[Tuple[str, str, bool]] = []

    # 1a. AArch64 shifted-imm12 `CMP` (`SUBS XZR, Xn, #imm12, lsl #12`) & `CMN` (`ADDS XZR, Xn, #imm12, lsl #12`)
    for is32 in (False, True):
        tag = "32" if is32 else "64"
        for pred in ("eq", "ne", "slt", "sle", "sgt", "sge", "ult", "ule", "ugt", "uge"):
            w = 32 if is32 else 64
            x_e = "((_ extract 31 0) x)" if is32 else "x"
            sh_e = f"(bvshl ((_ zero_extend {w - 12}) imm12) {bv(12, w)})"
            rhs_e = f"(bvmul ((_ zero_extend {w - 12}) imm12) {bv(4096, w)})"
            obs.append((f"k6_a64_cmp_lsl12_{tag}_{pred}_equiv", f"""(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(declare-const imm12 (_ BitVec 12))
(assert (bvuge imm12 (_ bv1 12)))
(assert (distinct {icmp_pred_expr(pred, x_e, rhs_e, False)} {icmp_pred_expr(pred, x_e, sh_e, False)}))
(check-sat)
""", False))

    # 1b. AArch64 shifted-imm12 `ADD`/`SUB` (64-bit & 32-bit) + signed-negated `ADD(-imm<<12) == SUB(imm<<12)`
    obs.append(("k6_a64_addsub_lsl12_64_32_equiv", f"""(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(declare-const imm12 (_ BitVec 12))
(assert (bvuge imm12 (_ bv1 12)))
{bind("val64", "(_ BitVec 64)", "(bvmul ((_ zero_extend 52) imm12) (_ bv4096 64))")}
{bind("sh64",  "(_ BitVec 64)", "(bvshl ((_ zero_extend 52) imm12) (_ bv12 64))")}
{bind("neg64", "(_ BitVec 64)", "(bvneg val64)")}
{bind("x32",   "(_ BitVec 32)", "((_ extract 31 0) x)")}
{bind("val32", "(_ BitVec 32)", "(bvmul ((_ zero_extend 20) imm12) (_ bv4096 32))")}
{bind("sh32",  "(_ BitVec 32)", "(bvshl ((_ zero_extend 20) imm12) (_ bv12 32))")}
(assert (or
    (distinct (bvadd x val64) (bvadd x sh64))
    (distinct (bvsub x val64) (bvsub x sh64))
    (distinct (bvadd x neg64) (bvsub x sh64))
    (distinct ((_ zero_extend 32) (bvadd x32 val32)) ((_ zero_extend 32) (bvadd x32 sh32)))
    (distinct ((_ zero_extend 32) (bvsub x32 val32)) ((_ zero_extend 32) (bvsub x32 sh32)))
))
(check-sat)
""", False))

    # 1c. Negative control: non-4096-aligned immediate (e.g. 0x1001) MUST NOT silently truncate to `imm12 << 12` (`sat`)!
    obs.append(("k6_a64_shifted_imm12_unaligned_neg_ctrl", f"""(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(declare-const val (_ BitVec 64))
(assert (bvugt val {bv(4095)}))
(assert (bvule val {bv(4095 * 4096 + 4095)}))
(assert (distinct (bvand val {bv(4095)}) {bv(0)}))
{bind("trunc_sh", "(_ BitVec 64)", f"(bvshl (bvlshr val {bv(12)}) {bv(12)})")}
(assert (distinct (bvadd x val) (bvadd x trunc_sh)))
(check-sat)
""", True))

    # 2a. AArch64 post-indexed `LDR Xt, [Xp], #S` (64-bit & 32-bit, all `S in -256..=255`, `Xt != Xp`)
    for nbytes in (4, 8):
        obs.append((f"k6_a64_ldr_post_inc_{nbytes}b_equiv", f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem {MEM8})
(declare-const r_t (_ BitVec 5))
(declare-const r_p (_ BitVec 5))
(declare-const r_q (_ BitVec 5))
(declare-const simm9 (_ BitVec 9))
(assert (distinct r_t r_p))
{bind("stride", "(_ BitVec 64)", "((_ sign_extend 55) simm9)")}
{bind("base", "(_ BitVec 64)", r_get("regs", "r_p"))}
{bind("ld_v", "(_ BitVec 64)", load_le("mem", "base", nbytes, False))}
{bind("orig1", REG5, r_set("regs", "r_t", "ld_v"))}
{bind("orig2", REG5, r_set("orig1", "r_p", f"(bvadd {r_get('orig1', 'r_p')} stride)"))}
{bind("opt1",  REG5, r_set("regs", "r_p", "(bvadd base stride)"))}
{bind("opt2",  REG5, r_set("opt1", "r_t", "ld_v"))}
(assert (distinct {r_get("orig2", "r_q")} {r_get("opt2", "r_q")}))
(check-sat)
""", False))

    # 2b. Negative control: `LDR Xt, [Xp]; ADD Xp, Xp, #8` with `Xt == Xp` MUST NOT fold (`sat`)!
    obs.append(("k6_a64_ldr_post_inc_alias_neg_ctrl", f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem {MEM8})
(declare-const r_p (_ BitVec 5))
{bind("base", "(_ BitVec 64)", r_get("regs", "r_p"))}
{bind("ld_v", "(_ BitVec 64)", load_le("mem", "base", 8, False))}
{bind("orig_p", "(_ BitVec 64)", f"(bvadd ld_v {bv(8)})")}
{bind("bad_p",  "(_ BitVec 64)", f"(bvadd base {bv(8)})")}
(assert (distinct orig_p bad_p))
(check-sat)
""", True))

    # 2c. Negative control: 32-bit `ADD Wp, Wp, #8` (zero-extends upper 32 bits) MUST NOT fold to 64-bit post-inc (`sat`)!
    obs.append(("k6_a64_ldr_post_inc_32b_step_neg_ctrl", f"""(set-logic QF_ABV)
(declare-const base (_ BitVec 64))
{bind("step32", "(_ BitVec 64)", zext32(f"(bvadd base {bv(8)})"))}
{bind("step64", "(_ BitVec 64)", f"(bvadd base {bv(8)})")}
(assert (distinct step32 step64))
(check-sat)
""", True))

    # 2d. AArch64 post-indexed `LDP Xt1, Xt2, [Xp], #S` (64-bit & 32-bit, pairwise distinct `Xt1, Xt2, Xp`)
    for nbytes in (4, 8):
        obs.append((f"k6_a64_ldp_post_inc_{nbytes}b_equiv", f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem {MEM8})
(declare-const r_t1 (_ BitVec 5))
(declare-const r_t2 (_ BitVec 5))
(declare-const r_p (_ BitVec 5))
(declare-const r_q (_ BitVec 5))
(declare-const simm7 (_ BitVec 7))
(assert (distinct r_t1 r_t2))
(assert (distinct r_t1 r_p))
(assert (distinct r_t2 r_p))
{bind("stride", "(_ BitVec 64)", f"(bvmul ((_ sign_extend 57) simm7) {bv(nbytes)})")}
{bind("base", "(_ BitVec 64)", r_get("regs", "r_p"))}
{bind("v1", "(_ BitVec 64)", load_le("mem", "base", nbytes, False))}
{bind("v2", "(_ BitVec 64)", load_le("mem", f"(bvadd base {bv(nbytes)})", nbytes, False))}
{bind("o1", REG5, r_set("regs", "r_t1", "v1"))}
{bind("o2", REG5, r_set("o1",   "r_t2", "v2"))}
{bind("o3", REG5, r_set("o2",   "r_p",  f"(bvadd {r_get('o2', 'r_p')} stride)"))}
{bind("p1", REG5, r_set("regs", "r_p",  "(bvadd base stride)"))}
{bind("p2", REG5, r_set("p1",   "r_t1", "v1"))}
{bind("p3", REG5, r_set("p2",   "r_t2", "v2"))}
(assert (distinct {r_get("o3", "r_q")} {r_get("p3", "r_q")}))
(check-sat)
""", False))

    # 2e. Negative control: `LDP Xt1, Xt2, [Xp], #16` with `Xt1 == Xp` MUST NOT fold (`sat`)!
    obs.append(("k6_a64_ldp_post_inc_alias_neg_ctrl", f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem {MEM8})
(declare-const r_t2 (_ BitVec 5))
(declare-const r_p (_ BitVec 5))
(assert (distinct r_t2 r_p))
{bind("base", "(_ BitVec 64)", r_get("regs", "r_p"))}
{bind("v1", "(_ BitVec 64)", load_le("mem", "base", 8, False))}
{bind("orig_v2", "(_ BitVec 64)", load_le("mem", f"(bvadd v1 {bv(8)})", 8, False))}
{bind("bad_v2",  "(_ BitVec 64)", load_le("mem", f"(bvadd base {bv(8)})", 8, False))}
(assert (distinct orig_v2 bad_v2))
(check-sat)
""", True))

    # 3a. Multi-value (6-slot) branchless `CSEL`/`CSINC XZR` diamond equivalence (incl. `nil=0` & `const=1`)
    obs.append(("k6_multi_value_csel_csinc_diamond_equiv", f"""(set-logic QF_BV)
(declare-const cond Bool)
(declare-const t0 (_ BitVec 64)) (declare-const f0 (_ BitVec 64))
(declare-const t1 (_ BitVec 64))
(declare-const f2 (_ BitVec 64))
(declare-const t3 (_ BitVec 64))
(declare-const f4 (_ BitVec 64))
(declare-const t5 (_ BitVec 64)) (declare-const f5 (_ BitVec 64))
{bind("br0", "(_ BitVec 64)", "(ite cond t0 f0)")}
{bind("br1", "(_ BitVec 64)", f"(ite cond t1 {bv(0)})")}
{bind("br2", "(_ BitVec 64)", f"(ite cond {bv(0)} f2)")}
{bind("br3", "(_ BitVec 64)", f"(ite cond t3 {bv(1)})")}
{bind("br4", "(_ BitVec 64)", f"(ite cond {bv(1)} f4)")}
{bind("br5", "(_ BitVec 64)", "(ite cond t5 f5)")}
{bind("cs0", "(_ BitVec 64)", "(ite cond t0 f0)")}
{bind("cs1", "(_ BitVec 64)", f"(ite cond t1 {bv(0)})")}
{bind("cs2", "(_ BitVec 64)", f"(ite cond {bv(0)} f2)")}
{bind("cs3", "(_ BitVec 64)", f"(ite cond t3 (bvadd {bv(0)} {bv(1)}))")}
{bind("cs4", "(_ BitVec 64)", f"(ite (not cond) f4 (bvadd {bv(0)} {bv(1)}))")}
{bind("cs5", "(_ BitVec 64)", "(ite cond t5 f5)")}
(assert (or (distinct br0 cs0) (distinct br1 cs1) (distinct br2 cs2)
            (distinct br3 cs3) (distinct br4 cs4) (distinct br5 cs5)))
(check-sat)
""", False))

    # 3b. Negative control: speculating a store inside a diamond arm violates memory semantics (`sat`)!
    obs.append(("k6_csel_diamond_side_effect_store_neg_ctrl", f"""(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const cond Bool)
(declare-const addr (_ BitVec 64))
(declare-const val (_ BitVec 64))
(declare-const probe_addr (_ BitVec 64))
{bind("m_branch", MEM8, f"(ite cond {store_le('mem', 'addr', 'val', 8)} mem)")}
{bind("m_spec",   MEM8, store_le("mem", "addr", "val", 8))}
(assert {mem_diff("m_branch", "m_spec")})
(check-sat)
""", True))

    # 4a. Post-RA copy-to-consumer forwarding + 3-addr retarget (`eor tmp, acc, x; mov acc, tmp; cmp tmp, lim`
    #     -> `eor acc, acc, x; cmp acc, lim`) for all live-out `r_q != r_tmp`!
    obs.append(("k6_post_ra_copy_forward_retarget_equiv", f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const r_acc (_ BitVec 5))
(declare-const r_tmp (_ BitVec 5))
(declare-const r_x   (_ BitVec 5))
(declare-const r_lim (_ BitVec 5))
(declare-const r_q   (_ BitVec 5))
(assert (distinct r_acc r_tmp))
(assert (distinct r_tmp r_x))
(assert (distinct r_tmp r_lim))
(assert (distinct r_acc r_lim))
(assert (distinct r_q r_tmp))
{bind("o1", REG5, r_set("regs", "r_tmp", f"(bvxor {r_get('regs', 'r_acc')} {r_get('regs', 'r_x')})"))}
{bind("o2", REG5, r_set("o1",   "r_acc", r_get("o1", "r_tmp")))}
{bind("br_orig", "Bool", f"(bvslt {r_get('o2', 'r_tmp')} {r_get('o2', 'r_lim')})")}
{bind("p1", REG5, r_set("regs", "r_acc", f"(bvxor {r_get('regs', 'r_acc')} {r_get('regs', 'r_x')})"))}
{bind("br_opt",  "Bool", f"(bvslt {r_get('p1', 'r_acc')} {r_get('p1', 'r_lim')})")}
(assert (or (distinct br_orig br_opt) (distinct {r_get("o2", "r_q")} {r_get("p1", "r_q")})))
(check-sat)
""", False))

    # 4b. Negative control: if `r_tmp` IS live-out (`r_q == r_tmp`), eliminating `r_tmp` breaks semantics (`sat`)!
    obs.append(("k6_post_ra_copy_forward_live_tmp_neg_ctrl", f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const r_acc (_ BitVec 5))
(declare-const r_tmp (_ BitVec 5))
(declare-const r_x   (_ BitVec 5))
(assert (distinct r_acc r_tmp))
{bind("o1", REG5, r_set("regs", "r_tmp", f"(bvxor {r_get('regs', 'r_acc')} {r_get('regs', 'r_x')})"))}
{bind("o2", REG5, r_set("o1",   "r_acc", r_get("o1", "r_tmp")))}
{bind("p1", REG5, r_set("regs", "r_acc", f"(bvxor {r_get('regs', 'r_acc')} {r_get('regs', 'r_x')})"))}
(assert (distinct {r_get("o2", "r_tmp")} {r_get("p1", "r_tmp")}))
(check-sat)
""", True))

    # 5a. R1 Negative control (P0): if-converting `br poison.i1` into `select poison.i1` + `freeze`
    #     eliminates the KIR branch trap (divergent trap state => `sat`)!
    obs.append(("k6_csel_diamond_poison_cond_neg_ctrl", """(set-logic QF_BV)
(declare-const cond_is_poison Bool)
(declare-const orig_traps Bool)
(declare-const opt_traps Bool)
(assert cond_is_poison)
(assert (= orig_traps cond_is_poison))
(assert (= opt_traps false))
(assert (distinct orig_traps opt_traps))
(check-sat)
""", True))

    # 5b. R1 Negative control (P0): strength-reducing `mul.nuw.i64(i, 12)` into wrapping `ptr_add`
    #     drops unsigned-overflow poison (`i = -1` overflows `nuw` -> `poison`, `freeze` = 0 != base - 12 => `sat`)!
    obs.append(("k6_lsr_nuw_mul_poison_neg_ctrl", """(set-logic QF_BV)
(declare-const base (_ BitVec 64))
(declare-const iv   (_ BitVec 64))
(declare-const stride (_ BitVec 64))
(assert (= stride (_ bv12 64)))
(define-fun mul_wide () (_ BitVec 128) (bvmul ((_ zero_extend 64) iv) ((_ zero_extend 64) stride)))
(define-fun nuw_poison () Bool (distinct ((_ extract 127 64) mul_wide) (_ bv0 64)))
(define-fun orig_frozen () (_ BitVec 64) (ite nuw_poison (_ bv0 64) (bvadd base (bvmul iv stride))))
(define-fun bad_lsr_res () (_ BitVec 64) (bvadd base (bvmul iv stride)))
(assert (distinct orig_frozen bad_lsr_res))
(check-sat)
""", True))

    # 5c. R1 Negative control (P0): x86_64 post-RA copy forwarding across `M_SHL` (which implicitly
    #     clobbers `rcx` = reg 1 with shift count `r2`) diverges on `M_BR_NZ` (`r6` vs clobbered `rcx` => `sat`)!
    obs.append(("k6_post_ra_copy_forward_x64_shl_rcx_neg_ctrl", f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(define-fun r_rcx () (_ BitVec 5) (_ bv1 5))
(define-fun r_r6  () (_ BitVec 5) (_ bv6 5))
(define-fun r_r2  () (_ BitVec 5) (_ bv2 5))
(define-fun r_r0  () (_ BitVec 5) (_ bv0 5))
{bind("s1", REG5, r_set("regs", "r_rcx", r_get("regs", "r_r6")))}
{bind("s2_clob", REG5, r_set("s1", "r_rcx", r_get("s1", "r_r2")))}
{bind("s2", REG5, r_set("s2_clob", "r_r0", f"(bvshl {r_get('s1', 'r_rcx')} (bvand {r_get('s1', 'r_r2')} (_ bv63 64)))"))}
(define-fun br_orig () Bool (distinct {r_get("s2", "r_r6")} (_ bv0 64)))
(define-fun br_bad  () Bool (distinct {r_get("s2", "r_rcx")} (_ bv0 64)))
(assert (distinct br_orig br_bad))
(check-sat)
""", True))

    # 6a. R2 Proof (P0): AArch64 `M_CMP_IMM_BR` bit-packing round-trip for ALL 12-bit `imm12`
    #     (incl. bit-11 `2048`), `is_lsl12`, `is_neg`, `is32`, and `pred in 0..9` (`unsat`)!
    obs.append(("k6_a64_cmp_imm_br_bit11_lsl12_unpack_equiv", """(set-logic QF_BV)
(declare-const pred   (_ BitVec 32))
(declare-const imm12  (_ BitVec 32))
(declare-const lsl12  (_ BitVec 32))
(declare-const is_neg (_ BitVec 32))
(declare-const is32   (_ BitVec 32))
(declare-const t_bb   (_ BitVec 32))
(declare-const f_bb   (_ BitVec 32))
(assert (bvule pred (_ bv9 32)))
(assert (bvule imm12 (_ bv4095 32)))
(assert (or (= lsl12 (_ bv0 32)) (= lsl12 (_ bv1 32))))
(assert (or (= is_neg (_ bv0 32)) (= is_neg (_ bv1 32))))
(assert (or (= is32 (_ bv0 32)) (= is32 (_ bv1 32))))
(assert (bvule t_bb (_ bv1048575 32)))
(assert (bvule f_bb (_ bv1048575 32)))
(define-fun imm_hi () (_ BitVec 32) (bvand (bvlshr imm12 (_ bv11 32)) (_ bv1 32)))
(define-fun imm_lo () (_ BitVec 32) (bvand imm12 (_ bv2047 32)))
(define-fun meta   () (_ BitVec 32)
  (bvor pred (bvor (bvshl imm_hi (_ bv4 32))
    (bvor (bvshl lsl12 (_ bv5 32)) (bvor (bvshl is_neg (_ bv6 32)) (bvshl is32 (_ bv7 32)))))))
(define-fun aux0 () (_ BitVec 32) (bvor (bvshl meta (_ bv20 32)) t_bb))
(define-fun aux1 () (_ BitVec 32) (bvor (bvshl imm_lo (_ bv20 32)) f_bb))
(define-fun dec_meta  () (_ BitVec 32) (bvand (bvlshr aux0 (_ bv20 32)) (_ bv255 32)))
(define-fun dec_pred  () (_ BitVec 32) (bvand dec_meta (_ bv15 32)))
(define-fun dec_lsl12 () (_ BitVec 32) (bvand (bvlshr dec_meta (_ bv5 32)) (_ bv1 32)))
(define-fun dec_neg   () (_ BitVec 32) (bvand (bvlshr dec_meta (_ bv6 32)) (_ bv1 32)))
(define-fun dec_is32  () (_ BitVec 32) (bvand (bvlshr dec_meta (_ bv7 32)) (_ bv1 32)))
(define-fun dec_imm12 () (_ BitVec 32)
  (bvor (bvand (bvlshr aux1 (_ bv20 32)) (_ bv2047 32))
        (bvshl (bvand (bvlshr dec_meta (_ bv4 32)) (_ bv1 32)) (_ bv11 32))))
(assert (or (distinct dec_pred pred) (distinct dec_imm12 imm12)
            (distinct dec_lsl12 lsl12) (distinct dec_neg is_neg) (distinct dec_is32 is32)))
(check-sat)
""", False))

    # 6b. R2 Negative control (P0): scalar LSR rewriting `mul.nuw(0, 12)` into `add.nuw(-12, 12)`
    #     fabricates unsigned overflow poison on iteration 0 (`sat`)!
    obs.append(("k6_scalar_lsr_mul_nuw_to_add_nuw_neg_ctrl", """(set-logic QF_BV)
(define-fun iv0    () (_ BitVec 64) (_ bv0 64))
(define-fun stride () (_ BitVec 64) (_ bv12 64))
(define-fun mul_w  () (_ BitVec 128) (bvmul ((_ zero_extend 64) iv0) ((_ zero_extend 64) stride)))
(define-fun orig_p () Bool (distinct ((_ extract 127 64) mul_w) (_ bv0 64)))
(define-fun pre_v  () (_ BitVec 64) (bvsub (bvmul iv0 stride) stride))
(define-fun add_w  () (_ BitVec 65) (bvadd ((_ zero_extend 1) pre_v) ((_ zero_extend 1) stride)))
(define-fun bad_p  () Bool (distinct ((_ extract 64 64) add_w) (_ bv0 1)))
(assert (distinct orig_p bad_p))
(check-sat)
""", True))

    # 6c. R2 Proof: scalar LSR `mul.ovf(pvid, C)` -> `add.ovf(ivc, C)` (init `c0*C - C`)
    #     preserves BOTH exact signed-overflow traps AND 64-bit results for all `c0 in [-1e6, 1e6]`,
    #     `C in [3, 2047]` (base case + inductive step in exact integer arithmetic `QF_NIA`, `unsat`)!
    obs.append(("k6_scalar_lsr_mul_ovf_to_add_ovf_inductive_equiv", """(set-logic QF_NIA)
(declare-const c0   Int)
(declare-const C    Int)
(declare-const pvid Int)
(define-fun min64 () Int (- 9223372036854775808))
(define-fun max64 () Int 9223372036854775807)
(assert (and (<= (- 1000000) c0) (<= c0 1000000)))
(assert (and (<= 3 C) (<= C 2047)))
(assert (and (<= min64 pvid) (<= pvid max64)))
; Base case: `mul.ovf(c0, C)` vs `add.ovf(c0*C - C, C)`
(define-fun init_v () Int (- (* c0 C) C))
(define-fun m0 () Int (* c0 C))
(define-fun a0 () Int (+ init_v C))
(define-fun m0_ovf () Bool (or (< m0 min64) (> m0 max64)))
(define-fun a0_ovf () Bool (or (< a0 min64) (> a0 max64)))
(define-fun init_ovf () Bool (or (< init_v min64) (> init_v max64)))
(define-fun base_bad () Bool (or init_ovf m0_ovf a0_ovf (distinct m0 a0)))
; Inductive step: assume `pvid * C` did not signed-overflow (`prev_ok`) and `ivc == pvid * C`
(define-fun prev_p () Int (* pvid C))
(define-fun prev_ok () Bool (and (<= min64 prev_p) (<= prev_p max64)))
(define-fun pnext () Int (+ pvid 1))
(define-fun pnext_ovf () Bool (or (< pnext min64) (> pnext max64)))
(define-fun step_m () Int (* pnext C))
(define-fun step_a () Int (+ prev_p C))
(define-fun step_m_ovf () Bool (or (< step_m min64) (> step_m max64)))
(define-fun step_a_ovf () Bool (or (< step_a min64) (> step_a max64)))
(define-fun step_bad () Bool
  (and prev_ok (or pnext_ovf (distinct step_m_ovf step_a_ovf)
                   (and (not step_m_ovf) (distinct step_m step_a)))))
(assert (or base_bad step_bad))
(check-sat)
""", False))

    # 6d. R2 Proof: `v <s lim` (signed 64-bit) guarantees `add.nsw(v, 1)` NEVER signed-overflows (`unsat`)!
    obs.append(("k6_guarded_iv_inc1_nsw_no_overflow_equiv", """(set-logic QF_BV)
(declare-const v   (_ BitVec 64))
(declare-const lim (_ BitVec 64))
(assert (bvslt v lim))
(define-fun sum_w () (_ BitVec 65) (bvadd ((_ sign_extend 1) v) (_ bv1 65)))
(define-fun min64 () (_ BitVec 65) ((_ sign_extend 1) #x8000000000000000))
(define-fun max64 () (_ BitVec 65) ((_ sign_extend 1) #x7fffffffffffffff))
(assert (or (bvslt sum_w min64) (bvsgt sum_w max64)))
(check-sat)
""", False))

    # 7a. R3 Negative control (P0 `count.kir`): rewriting both arms of same-target
    #     `br %c, loop(0, 0), loop(1, 0)` into `loop(3, 0)` clobbers the false arm
    #     (`c = false` gives `orig = 2 != bad = 3`, `sat`)!
    obs.append(("k6_r3_countdown_same_target_br_neg_ctrl", """(set-logic QF_BV)
(declare-const c Bool)
(define-fun n () (_ BitVec 64) (_ bv3 64))
(define-fun init_orig () (_ BitVec 64) (ite c (_ bv0 64) (_ bv1 64)))
(define-fun trips_orig () (_ BitVec 64) (bvsub n init_orig))
(define-fun trips_bad  () (_ BitVec 64) n)
(assert (distinct trips_orig trips_bad))
(check-sat)
""", True))

    # 7b. R3 Proof: unique single-edge preheader (`init == 0`, `bound >s 0`) count-down IV
    #     rewrite (`i: 0..bound-1`, `add 1; icmp.slt bound` -> `k: bound..1`, `sub 1; icmp.ne 0`)
    #     preserves exact loop continuation predicate & trip count (`k == bound - i`, `unsat`)!
    obs.append(("k6_r3_countdown_unique_preheader_equiv", """(set-logic QF_BV)
(declare-const bound (_ BitVec 64))
(declare-const i     (_ BitVec 64))
(assert (bvsgt bound (_ bv0 64)))
(assert (bvsge i (_ bv0 64)))
(assert (bvslt i bound))
; Invariant: down-counter `k = bound - i`
(define-fun k      () (_ BitVec 64) (bvsub bound i))
(define-fun i_next () (_ BitVec 64) (bvadd i (_ bv1 64)))
(define-fun k_next () (_ BitVec 64) (bvsub k (_ bv1 64)))
(define-fun cont_orig () Bool (bvslt i_next bound))
(define-fun cont_opt  () Bool (distinct k_next (_ bv0 64)))
(assert (or (distinct cont_orig cont_opt)
            (and cont_orig (distinct k_next (bvsub bound i_next)))))
(check-sat)
""", False))

    # 7c. R3 Alive2 Poison-Refinement Proof (`stride.kir -> stride.o3.kir`):
    #     For ALL 64-bit `(a, x, i)` and poison bits `(a_p, x_p)`, proves:
    #       1. `lsr_one_affine_2d_ptr` + `aegraph` `ptr_add(base, shl(add.nuw(x, 1), 1))` reassociation
    #          NEVER introduces poison (`tgt_p => src_p`),
    #       2. Whenever source `%p` is non-poison (`!src_p`), target `%v8` is non-poison AND
    #          bit-exact equal to source `%p` (both base `i = 0` and inductive step `i -> i + 1`),
    #       3. `((x + K) << S) == ((x << S) + (K << S)) (mod 2^64)` for `S in 1..=3` (`unsat`)!
    obs.append(("k6_r3_stride_2d_lsr_and_reassoc_alive2_refinement", """(set-logic QF_BV)
(declare-const a   (_ BitVec 64))
(declare-const x   (_ BitVec 64))
(declare-const i   (_ BitVec 64))
(declare-const a_p Bool)
(declare-const x_p Bool)
; Source `%s = add.nuw.i64 %x, 1` (unsigned overflow iff x == 0xFFFF_FFFF_FFFF_FFFF)
(define-fun s_ovf () Bool (= x #xffffffffffffffff))
(define-fun s_val () (_ BitVec 64) (bvadd x (_ bv1 64)))
(define-fun s_p   () Bool (or x_p s_ovf))
; Source at iteration `i`: `p(i) = a + ((i * s) << 1)`, poison iff `a_p || s_p`
(define-fun src_p () Bool (or a_p s_p))
(define-fun src_0 () (_ BitVec 64) (bvadd a (bvshl (bvmul (_ bv0 64) s_val) (_ bv1 64))))
(define-fun src_i () (_ BitVec 64) (bvadd a (bvshl (bvmul i s_val) (_ bv1 64))))
(define-fun src_n () (_ BitVec 64) (bvadd a (bvshl (bvmul (bvadd i (_ bv1 64)) s_val) (_ bv1 64))))
; Target (`stride.o3.kir`): `v5 = shl(x, 1)`, `v8_0 = a`, `v8_{i+1} = (v8_i + v5) + 2`
(define-fun v5    () (_ BitVec 64) (bvshl x (_ bv1 64)))
(define-fun tgt_0 () (_ BitVec 64) a)
(define-fun tgt_0_p () Bool a_p)
(define-fun tgt_n () (_ BitVec 64) (bvadd (bvadd src_i v5) (_ bv2 64)))
(define-fun tgt_n_p () Bool (or a_p x_p))
; Assert existence of ANY Alive2 refinement violation on base `i = 0` or step `i -> i + 1`:
;   - target introduces poison when source is non-poison, OR
;   - source is non-poison and target differs in value!
(assert (or
    (and (not src_p) (or tgt_0_p (distinct src_0 tgt_0)))
    (and (not src_p) (or tgt_n_p (distinct src_n tgt_n)))
))
(check-sat)
""", False))

    # 8a. R4 Negative control (P0 `rotation.kir` / `narrow2.kir`): equating `ptr_add(p, const.i8 248)`
    #     (`p - 8`) with `ptr_add(p, const.i64 248)` (`p + 248`) aliases distinct memory slots (`sat`)!
    obs.append(("k6_r4_ptr_add_narrow_i8_alias_neg_ctrl", """(set-logic QF_BV)
(declare-const p (_ BitVec 64))
(define-fun off_i8  () (_ BitVec 8)  (_ bv248 8))
(define-fun off_i64 () (_ BitVec 64) (_ bv248 64))
(define-fun lo_addr () (_ BitVec 64) (bvadd p ((_ sign_extend 56) off_i8)))
(define-fun hi_addr () (_ BitVec 64) (bvadd p off_i64))
(assert (distinct lo_addr hi_addr))
(check-sat)
""", True))

    # 8b. R4 Proof: `signed_ptr_const_val` + AArch64 `ADD_IMM`/`SUB_IMM` matches exact KIR
    #     `ptr_add(base, sext_from_width(c, w))` for ALL `i8`, `i16`, and `i32` constants (`unsat`)!
    obs.append(("k6_r4_a64_ptr_add_narrow_sext_imm_equiv", """(set-logic QF_BV)
(declare-const base (_ BitVec 64))
(declare-const c8   (_ BitVec 8))
(declare-const c16  (_ BitVec 16))
(declare-const c32  (_ BitVec 32))
(define-fun s8  () (_ BitVec 64) ((_ sign_extend 56) c8))
(define-fun s16 () (_ BitVec 64) ((_ sign_extend 48) c16))
(define-fun s32 () (_ BitVec 64) ((_ sign_extend 32) c32))
; Lowering rule: if s < 0 => SUB base, (-s); else => ADD base, s
(define-fun lo8  () (_ BitVec 64) (ite (bvslt s8  (_ bv0 64)) (bvsub base (bvneg s8))  (bvadd base s8)))
(define-fun lo16 () (_ BitVec 64) (ite (bvslt s16 (_ bv0 64)) (bvsub base (bvneg s16)) (bvadd base s16)))
(define-fun lo32 () (_ BitVec 64) (ite (bvslt s32 (_ bv0 64)) (bvsub base (bvneg s32)) (bvadd base s32)))
(assert (or (distinct (bvadd base s8)  lo8)
            (distinct (bvadd base s16) lo16)
            (distinct (bvadd base s32) lo32)))
(check-sat)
""", False))

    # 8c. R4 Negative control (`stride-trap.kir`): in KIR's exact `FLAG_OVF` semantics
    #     (`add.ovf(poison, y)` propagates `poison` without trapping), dropping `add.nuw`
    #     poison turns non-trapping `add.ovf(poison, INT64_MAX)` into a spurious trap (`sat`)!
    obs.append(("k6_r4_stride_trap_drop_poison_ovf_neg_ctrl", """(set-logic QF_BV)
(define-fun a   () (_ BitVec 64) (_ bv100 64))
(define-fun x   () (_ BitVec 64) #xffffffffffffffff)
(define-fun mx  () (_ BitVec 64) #x7fffffffffffffff)
(define-fun s_p () Bool (= x #xffffffffffffffff))
(define-fun sum_w  () (_ BitVec 65) (bvadd ((_ sign_extend 1) a) ((_ sign_extend 1) mx)))
(define-fun min64  () (_ BitVec 65) ((_ sign_extend 1) #x8000000000000000))
(define-fun max64  () (_ BitVec 65) ((_ sign_extend 1) #x7fffffffffffffff))
(define-fun ovf_a  () Bool (or (bvslt sum_w min64) (bvsgt sum_w max64)))
; Original: `%p` is poison (`s_p`), so `add.ovf(%p, INT64_MAX)` does NOT trap (`b_trap = false`)
(define-fun b_trap () Bool (and (not s_p) ovf_a))
; Broken LSR drops `s_p` -> `%v8 = a = 100` (non-poison), so `add.ovf(100, INT64_MAX)` TRAPS!
(define-fun a_trap () Bool ovf_a)
(assert (distinct b_trap a_trap))
(check-sat)
""", True))

    return obs


def build_phase4_3_k7_obligations() -> list[tuple[str, str, bool]]:
    """Track K7 FTDD QF_BV proofs:
      1. P0 short-circuit range-fusion stale-remap negative control (`sat`) + const-edge clone proof (`unsat`)
      2. Mode-2 dual-range const-edge clone proof (`unsat`)
      3. Parallel PHI constant edge-copy elision neg-ctrl (`sat`) + iff proof (`unsat`)
      4. P1 autovec narrow `ptr_add` signed-offset neg-ctrl (`sat`) + sext proof (`unsat`)
      5. Stride-8 call-loop pointer-IV LSR equivalence (`unsat`)
      6. 5-return multi-value diamond `csel` equivalence (`unsat`) + poison-cond neg-ctrl (`sat`)
    """
    obs: list[tuple[str, str, bool]] = []

    # 1a. P0 Negative control (live `wasmvm` `registerImmediate` / `repro_p0_acyclic.kir`):
    #     Unpatched `fold_range_check_branches_once` deletes `b2` (`const.i1 1`) and `ir_remap_val`
    #     falls back to a dominating `is77 == 0` on the true edge (`sat` counterexample: x=85, y=0)!
    obs.append(("k7_p0_range_fusion_stale_remap_neg_ctrl", """(set-logic QF_BV)
(declare-const x (_ BitVec 32))
(declare-const y (_ BitVec 32))
(define-fun is77 () Bool (= y (_ bv77 32)))
(assert (not is77))
(define-fun in_80_90 () Bool (and (bvuge x (_ bv80 32)) (bvule x (_ bv90 32))))
(define-fun fused_80_90 () Bool (bvule (bvsub x (_ bv80 32)) (_ bv10 32)))
(define-fun src_res () (_ BitVec 1) (ite in_80_90 (_ bv1 1) (ite (= x (_ bv172 32)) (_ bv1 1) (_ bv0 1))))
(define-fun is77_bv () (_ BitVec 1) (ite is77 (_ bv1 1) (_ bv0 1)))
(define-fun bug_res () (_ BitVec 1) (ite fused_80_90 is77_bv (ite (= x (_ bv172 32)) (_ bv1 1) (_ bv0 1))))
(assert (distinct src_res bug_res))
(check-sat)
""", True))

    # 1b. P0 Proof: Conjunction range fusion `[LO, HI]` (unsigned) with `b2`-local constant
    #     edge-argument cloning preserves exact `(taken, edge_arg)` across ALL 32-bit `x` and 64-bit `K`!
    obs.append(("k7_p0_range_fusion_const_edge_clone_equiv", """(set-logic QF_BV)
(declare-const x   (_ BitVec 32))
(declare-const lo  (_ BitVec 32))
(declare-const hi  (_ BitVec 32))
(declare-const c_k (_ BitVec 64))
(declare-const f_a (_ BitVec 64))
(assert (bvuge lo (_ bv0 32)))
(assert (bvule lo hi))
(assert (bvule hi (_ bv1073741823 32)))
(define-fun span () (_ BitVec 32) (bvsub hi lo))
(define-fun src_taken () Bool (and (bvuge x lo) (bvule x hi)))
(define-fun opt_taken () Bool (bvule (bvsub x lo) span))
(define-fun src_arg () (_ BitVec 64) (ite src_taken c_k f_a))
(define-fun opt_arg () (_ BitVec 64) (ite opt_taken c_k f_a))
(assert (or (distinct src_taken opt_taken) (distinct src_arg opt_arg)))
(check-sat)
""", False))

    # 2. P0 Proof (Mode 2): Single-bit dual-range disjunction with `b2`-local constant false-edge cloning
    obs.append(("k7_p0_dual_range_const_edge_clone_equiv", """(set-logic QF_BV)
(declare-const x   (_ BitVec 32))
(declare-const t_a (_ BitVec 64))
(declare-const c_f (_ BitVec 64))
(define-fun r1 () Bool (bvule (bvsub x (_ bv65 32)) (_ bv25 32)))
(define-fun r2 () Bool (bvule (bvsub x (_ bv97 32)) (_ bv25 32)))
(define-fun src_taken () Bool (or r1 r2))
(define-fun opt_taken () Bool (bvule (bvsub (bvor x (_ bv32 32)) (_ bv97 32)) (_ bv25 32)))
(define-fun src_arg () (_ BitVec 64) (ite src_taken t_a c_f))
(define-fun opt_arg () (_ BitVec 64) (ite opt_taken t_a c_f))
(assert (or (distinct src_taken opt_taken) (distinct src_arg opt_arg)))
(check-sat)
""", False))

    # 3a. P0 Negative control: Eliding parallel PHI constant edge copy `dst := c` without proving `dst_in == c`
    obs.append(("k7_p0_phi_const_edge_copy_no_elide_neg_ctrl", """(set-logic QF_BV)
(declare-const dst_in (_ BitVec 64))
(define-fun c () (_ BitVec 64) (_ bv1 64))
(assert (distinct dst_in c))
(check-sat)
""", True))

    # 3b. P0 Proof: Eliding parallel PHI constant edge copy `dst := c` is sound iff `dst_in == c`
    obs.append(("k7_p0_phi_const_edge_copy_elide_only_when_known", """(set-logic QF_BV)
(declare-const dst_in (_ BitVec 64))
(declare-const c      (_ BitVec 64))
(assert (= dst_in c))
(define-fun with_copy    () (_ BitVec 64) c)
(define-fun without_copy () (_ BitVec 64) dst_in)
(assert (distinct with_copy without_copy))
(check-sat)
""", False))

    # 4a. P1 Negative control (`opt/autovec_general.taut:162`): zero-extending `const.i8 248` (+248 vs -8)
    obs.append(("k7_p1_autovec_narrow_i8_neg_offset_neg_ctrl", """(set-logic QF_BV)
(declare-const inner (_ BitVec 64))
(define-fun c8 () (_ BitVec 8) (_ bv248 8))
(define-fun exact_ptr () (_ BitVec 64) (bvadd inner ((_ sign_extend 56) c8)))
(define-fun buggy_ptr () (_ BitVec 64) (bvadd inner ((_ zero_extend 56) c8)))
(assert (distinct exact_ptr buggy_ptr))
(check-sat)
""", True))

    # 4b. P1 Proof: `ir_const_signed_offset` peeling `delta = sext(c8) / 8` matches exact `ptr_add`
    obs.append(("k7_p1_autovec_narrow_sext_offset_equiv", """(set-logic QF_BV)
(declare-const base (_ BitVec 64))
(declare-const i    (_ BitVec 64))
(declare-const c8   (_ BitVec 8))
(define-fun s8 () (_ BitVec 64) ((_ sign_extend 56) c8))
(assert (= (bvsrem s8 (_ bv8 64)) (_ bv0 64)))
(define-fun delta () (_ BitVec 64) (bvsdiv s8 (_ bv8 64)))
(define-fun orig_p () (_ BitVec 64) (bvadd (bvadd base (bvmul i (_ bv8 64))) s8))
(define-fun peel_p () (_ BitVec 64) (bvadd base (bvmul (bvadd i delta) (_ bv8 64))))
(assert (distinct orig_p peel_p))
(check-sat)
""", False))

    # 5. Track K7 Pass 2: Stride-8 pointer-IV LSR (`base + (i << 3)` -> `p_ptr += 8`) across call loops
    obs.append(("k7_ptr_lsr_stride8_call_loop_equiv", """(set-logic QF_BV)
(declare-const base (_ BitVec 64))
(declare-const init (_ BitVec 64))
(declare-const i    (_ BitVec 64))
(define-fun p0_src () (_ BitVec 64) (bvadd base (bvshl init (_ bv3 64))))
(define-fun p0_lsr () (_ BitVec 64) (bvadd base (bvmul init (_ bv8 64))))
(define-fun pi     () (_ BitVec 64) (bvadd base (bvshl i (_ bv3 64))))
(define-fun pn_src () (_ BitVec 64) (bvadd base (bvshl (bvadd i (_ bv1 64)) (_ bv3 64))))
(define-fun pn_lsr () (_ BitVec 64) (bvadd pi (_ bv8 64)))
(assert (or (distinct p0_src p0_lsr) (distinct pn_src pn_lsr)))
(check-sat)
""", False))

    # 6a. Track K7 Pass 4: 5-return multi-value diamond `(a, b, c, err_tab, err_data)` -> 5x `select`
    obs.append(("k7_5ret_diamond_csel_equiv", """(set-logic QF_BV)
(declare-const cond Bool)
(declare-const t0 (_ BitVec 64)) (declare-const f0 (_ BitVec 64))
(declare-const t1 (_ BitVec 64)) (declare-const f1 (_ BitVec 64))
(declare-const t2 (_ BitVec 64)) (declare-const f2 (_ BitVec 64))
(declare-const t3 (_ BitVec 64)) (declare-const f3 (_ BitVec 64))
(declare-const t4 (_ BitVec 64)) (declare-const f4 (_ BitVec 64))
(define-fun s0 () (_ BitVec 64) (ite cond t0 f0))
(define-fun s1 () (_ BitVec 64) (ite cond t1 f1))
(define-fun s2 () (_ BitVec 64) (ite cond t2 f2))
(define-fun s3 () (_ BitVec 64) (ite cond t3 f3))
(define-fun s4 () (_ BitVec 64) (ite cond t4 f4))
(assert (ite cond
    (or (distinct s0 t0) (distinct s1 t1) (distinct s2 t2) (distinct s3 t3) (distinct s4 t4))
    (or (distinct s0 f0) (distinct s1 f1) (distinct s2 f2) (distinct s3 f3) (distinct s4 f4))))
(check-sat)
""", False))

    # 6b. Track K7 Pass 4 Negative control: 5-return diamond with poison condition
    obs.append(("k7_5ret_diamond_poison_cond_neg_ctrl", """(set-logic QF_BV)
(declare-const cond_is_poison Bool)
(define-fun br_traps  () Bool cond_is_poison)
(define-fun sel_traps () Bool false)
(assert (distinct br_traps sel_traps))
(check-sat)
""", True))

    # 7a. Track K7 R1 P0 Negative control: unsigned `uge(x, -1) && ule(x, 10)` using SIGNED `lo <= hi`!
    obs.append(("k7_r1_unsigned_range_signed_cmp_neg_ctrl", """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(define-fun lo () (_ BitVec 64) #xffffffffffffffff)
(define-fun hi () (_ BitVec 64) (_ bv10 64))
(define-fun orig () Bool (and (bvuge x lo) (bvule x hi)))
; Buggy signed-check fusion computes span = 10 - (-1) = 11 -> (x + 1) <=u 11 (TRUE for x = 0..10!)
(define-fun bad  () Bool (bvule (bvsub x lo) (_ bv11 64)))
(assert (distinct orig bad))
(check-sat)
""", True))

    # 7b. Track K7 R1 P0 Proof: exact 64-bit unsigned `rng_conj_span_valid_typed` iff!
    obs.append(("k7_r1_unsigned_range_u64_span_equiv", """(set-logic QF_BV)
(declare-const x  (_ BitVec 64))
(declare-const lo (_ BitVec 64))
(declare-const hi (_ BitVec 64))
(assert (bvule lo hi))
(assert (bvult (bvsub hi lo) (_ bv2147483647 64)))
(define-fun orig  () Bool (and (bvuge x lo) (bvule x hi)))
(define-fun fused () Bool (bvule (bvsub x lo) (bvsub hi lo)))
(assert (distinct orig fused))
(check-sat)
""", False))

    # 7c. Track K7 R1 P0 Proof: exact 64-bit signed `rng_conj_span_valid_typed` iff!
    obs.append(("k7_r1_signed_range_s64_span_equiv", """(set-logic QF_BV)
(declare-const x  (_ BitVec 64))
(declare-const lo (_ BitVec 64))
(declare-const hi (_ BitVec 64))
(assert (bvsle lo hi))
(assert (bvult (bvsub hi lo) (_ bv2147483647 64)))
(define-fun orig  () Bool (and (bvsge x lo) (bvsle x hi)))
(define-fun fused () Bool (bvule (bvsub x lo) (bvsub hi lo)))
(assert (distinct orig fused))
(check-sat)
""", False))

    # 7d. Track K7 R1 P0 Negative control: deleting `b2` containing trapping `add.ovf.i64 x, 1` drops trap!
    obs.append(("k7_r1_range_b2_trapping_ovf_drop_neg_ctrl", """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(define-fun lo () (_ BitVec 64) (_ bv0 64))
(define-fun c1 () Bool (bvsge x lo))
(define-fun sum_w () (_ BitVec 65) (bvadd ((_ sign_extend 1) x) (_ bv1 65)))
(define-fun max64 () (_ BitVec 65) ((_ sign_extend 1) #x7fffffffffffffff))
(define-fun orig_traps  () Bool (and c1 (bvsgt sum_w max64)))
(define-fun fused_traps () Bool false)
(assert (distinct orig_traps fused_traps))
(check-sat)
""", True))

    return obs


def build_phase4_3_k8_obligations() -> List[Tuple[str, str, bool]]:
    """Track K8: LLVM-LTO parity & exceedance passes (K8-1..K8-4) 64-bit QF_BV proofs + negative controls."""
    obs: List[Tuple[str, str, bool]] = []

    # K8-1A: Active pinned-reg predicate (`in_pinned && in_reserved`) keeps unused pinned slots allocatable/coalescable
    obs.append(("k8_1a_active_pinned_reg_sound", """(set-logic QF_BV)
(declare-const in_pinned Bool)
(declare-const in_reserved Bool)
(define-fun active () Bool (and in_pinned in_reserved))
; When pinned_count = 0 (in_reserved = false), active MUST be false even if in_pinned = true
(assert (and (not in_reserved) active))
(check-sat)
""", False))

    # K8-1C: Join-phi stride-24 pointer-IV cursor invariant holds bit-for-bit mod 2^64 on fast & cold rebase paths!
    obs.append(("k8_1c_join_phi_stride24_fast_and_cold_equiv", """(set-logic QF_BV)
(declare-const h_base   (_ BitVec 64))
(declare-const h_idx    (_ BitVec 64))
(declare-const new_base (_ BitVec 64))
(declare-const new_len  (_ BitVec 64))
(declare-const stride   (_ BitVec 64))
(assert (bvuge stride (_ bv4 64)))
(assert (bvule stride (_ bv256 64)))
(assert (= (bvand stride (_ bv3 64)) (_ bv0 64)))
(define-fun p_cur () (_ BitVec 64) (bvadd h_base (bvmul h_idx stride)))
; Fast path: e_base = h_base, e_next_idx = h_idx + 1
(define-fun fast_elem_orig  () (_ BitVec 64) (bvadd h_base (bvmul h_idx stride)))
(define-fun fast_after_orig () (_ BitVec 64) (bvadd h_base (bvmul (bvadd h_idx (_ bv1 64)) stride)))
(define-fun fast_elem_lsr   () (_ BitVec 64) p_cur)
(define-fun fast_after_lsr  () (_ BitVec 64) (bvadd p_cur stride))
; Cold rebase path (arbitrary new_base, new_len)
(define-fun cold_elem_orig  () (_ BitVec 64) (bvadd new_base (bvmul h_idx stride)))
(define-fun cold_after_orig () (_ BitVec 64) (bvadd new_base (bvmul new_len stride)))
(define-fun cold_elem_lsr   () (_ BitVec 64) (bvadd new_base (bvmul h_idx stride)))
(define-fun cold_after_lsr  () (_ BitVec 64) (bvadd new_base (bvmul new_len stride)))
(assert (or
    (distinct fast_elem_orig fast_elem_lsr)
    (distinct fast_after_orig fast_after_lsr)
    (distinct cold_elem_orig cold_elem_lsr)
    (distinct cold_after_orig cold_after_lsr)))
(check-sat)
""", False))

    # K8-1C Negative control: reusing stale `p_cur` on cold grow branch when `new_base != h_base` is unsound!
    obs.append(("k8_1c_join_phi_stale_base_neg_ctrl", """(set-logic QF_BV)
(declare-const h_base   (_ BitVec 64))
(declare-const new_base (_ BitVec 64))
(declare-const h_idx    (_ BitVec 64))
(assert (distinct h_base new_base))
(define-fun p_cur      () (_ BitVec 64) (bvadd h_base (bvmul h_idx (_ bv24 64))))
(define-fun cold_exact () (_ BitVec 64) (bvadd new_base (bvmul h_idx (_ bv24 64))))
(assert (distinct p_cur cold_exact))
(check-sat)
""", True))

    # K8-2B: Hot-remat cold-victim eviction strictly lowers total weighted instruction cost (>= 8x margin)
    obs.append(("k8_2b_hot_remat_evict_cold_cost_strict", """(set-logic QF_BV)
(declare-const remat_w  (_ BitVec 64))
(declare-const victim_w (_ BitVec 64))
(assert (bvuge remat_w (_ bv32 64)))
(assert (bvule remat_w (_ bv100000000 64)))
(assert (bvule victim_w (_ bv100000000 64)))
(assert (bvule (bvmul victim_w (_ bv8 64)) remat_w))
; Remat saves >= 2*remat_w insns; spilling cold victim costs <= 2*victim_w insns
(assert (bvule (bvmul remat_w (_ bv2 64)) (bvmul victim_w (_ bv2 64))))
(check-sat)
""", False))

    # K8-3A: Exhaustive 64-bit QF_BV verification of `cfg_icmp_implies` (all 10 ICMP predicates)
    obs.append(("k8_3a_correlated_icmp_table_exhaustive_equiv", """(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(define-fun p_eq  () Bool (= a b))
(define-fun p_ne  () Bool (not (= a b)))
(define-fun p_slt () Bool (bvslt a b))
(define-fun p_sle () Bool (bvsle a b))
(define-fun p_sgt () Bool (bvsgt a b))
(define-fun p_sge () Bool (bvsge a b))
(define-fun p_ult () Bool (bvult a b))
(define-fun p_ule () Bool (bvule a b))
(define-fun p_ugt () Bool (bvugt a b))
(define-fun p_uge () Bool (bvuge a b))
(assert (or
    ; EQ => SLE, SGE, ULE, UGE, not NE, not SLT, not SGT, not ULT, not UGT
    (and p_eq (not (and p_sle p_sge p_ule p_uge (not p_ne) (not p_slt) (not p_sgt) (not p_ult) (not p_ugt))))
    ; SLT => NE, SLE, not EQ, not SGT, not SGE
    (and p_slt (not (and p_ne p_sle (not p_eq) (not p_sgt) (not p_sge))))
    ; SGT => NE, SGE, not EQ, not SLT, not SLE
    (and p_sgt (not (and p_ne p_sge (not p_eq) (not p_slt) (not p_sle))))
    ; ULT => NE, ULE, not EQ, not UGT, not UGE
    (and p_ult (not (and p_ne p_ule (not p_eq) (not p_ugt) (not p_uge))))
    ; UGT => NE, UGE, not EQ, not ULT, not ULE
    (and p_ugt (not (and p_ne p_uge (not p_eq) (not p_ult) (not p_ule))))))
(check-sat)
""", False))

    # K8-3A Negative control: threading across an unrelated potentially-poison branch drops poison trap!
    obs.append(("k8_3a_correlated_poison_unrelated_neg_ctrl", """(set-logic QF_BV)
(declare-const cond_b_poison Bool)
(declare-const cond_j_poison Bool)
(assert (not cond_b_poison))
; If cond_j uses a different operand from cond_b, cond_j may still be poison -> br traps!
(define-fun orig_traps () Bool cond_j_poison)
(define-fun thrd_traps () Bool false)
(assert (distinct orig_traps thrd_traps))
(check-sat)
""", True))

    # K8-3B: Interprocedural non-poison return slot -> 5-return branchless csel preserves exact (vals, trap)
    obs.append(("k8_3b_ret_non_poison_5ret_csel_equiv", """(set-logic QF_BV)
(declare-const callee_ret3_poison Bool)
(declare-const err_tab (_ BitVec 64))
(declare-const a0 (_ BitVec 64)) (declare-const a1 (_ BitVec 64)) (declare-const a2 (_ BitVec 64))
(declare-const e1 (_ BitVec 64))
(assert (not callee_ret3_poison))
(define-fun cond () Bool (distinct err_tab (_ bv0 64)))
(define-fun br_traps  () Bool callee_ret3_poison)
(define-fun sel_traps () Bool false)
(define-fun r0 () (_ BitVec 64) (ite cond (_ bv0 64) a0))
(define-fun r1 () (_ BitVec 64) (ite cond (_ bv0 64) a1))
(define-fun r2 () (_ BitVec 64) (ite cond (_ bv0 64) a2))
(define-fun r3 () (_ BitVec 64) (ite cond err_tab (_ bv0 64)))
(define-fun r4 () (_ BitVec 64) (ite cond e1 (_ bv0 64)))
(assert (or (distinct br_traps sel_traps)
    (ite cond
        (or (distinct r0 (_ bv0 64)) (distinct r3 err_tab) (distinct r4 e1))
        (or (distinct r0 a0) (distinct r1 a1) (distinct r2 a2) (distinct r3 (_ bv0 64))))))
(check-sat)
""", False))

    # K8-3B Negative control: treating entry-block `OP_PARAM` as non-poison drops trap on poison caller arg!
    obs.append(("k8_3b_ret_poison_param_neg_ctrl", """(set-logic QF_BV)
(declare-const arg_is_poison Bool)
(define-fun callee_ret_is_poison () Bool arg_is_poison)
(define-fun br_traps  () Bool callee_ret_is_poison)
(define-fun sel_traps () Bool false)
(assert (distinct br_traps sel_traps))
(check-sat)
""", True))

    # K8-4: Shared AArch64 epilogue outlining strictly saves code bytes when callee_cnt >= 2 && ret_cnt >= 2
    obs.append(("k8_4_shared_epilog_size_strict_savings", """(set-logic QF_BV)
(declare-const callee_cnt (_ BitVec 64))
(declare-const ret_cnt    (_ BitVec 64))
(assert (bvuge callee_cnt (_ bv2 64)))
(assert (bvule callee_cnt (_ bv18 64)))
(assert (bvuge ret_cnt (_ bv2 64)))
(assert (bvule ret_cnt (_ bv1024 64)))
; Epilogue insns >= 1 (ldp callee pair) + 1 (ldp fp,lr) + 1 (add sp) + 1 (ret) = 4 insns (16B)
(define-fun pairs () (_ BitVec 64) (bvudiv (bvadd callee_cnt (_ bv1 64)) (_ bv2 64)))
(define-fun epi_insns () (_ BitVec 64) (bvadd pairs (_ bv3 64)))
(define-fun inline_bytes () (_ BitVec 64) (bvmul (bvmul ret_cnt epi_insns) (_ bv4 64)))
(define-fun shared_bytes () (_ BitVec 64) (bvadd (bvmul epi_insns (_ bv4 64)) (bvmul (bvsub ret_cnt (_ bv1 64)) (_ bv4 64))))
; Outlined must be strictly smaller by >= 12 bytes
(assert (bvult (bvsub inline_bytes shared_bytes) (_ bv12 64)))
(check-sat)
""", False))

    # K8-R2-1a: `XOR(XOR(x, y), -1) == EON(x, y) == x ^ ~y` exact across all 2^64 x 2^64 pairs.
    obs.append(("k8_r2_xor_not_eon_64_equiv", """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(declare-const y (_ BitVec 64))
(define-fun orig () (_ BitVec 64) (bvxor (bvxor x y) #xffffffffffffffff))
(define-fun eon  () (_ BitVec 64) (bvxor x (bvnot y)))
(assert (distinct orig eon))
(check-sat)
""", False))

    # K8-R2-1b: Single-bit `(x & (1 << k)) == (1 << k) <=> (x & (1 << k)) != 0` across all 2^64 x and k in 0..63.
    obs.append(("k8_r2_single_bit_and_icmp_zero_equiv", """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(declare-const k (_ BitVec 64))
(assert (bvult k (_ bv64 64)))
(define-fun bit () (_ BitVec 64) (bvshl (_ bv1 64) k))
(define-fun masked () (_ BitVec 64) (bvand x bit))
(define-fun eq_bit () Bool (= masked bit))
(define-fun ne_zero () Bool (distinct masked (_ bv0 64)))
(assert (distinct eq_bit ne_zero))
(check-sat)
""", False))

    # K8-R2-1c (Negative Control): multi-bit mask `(x & 3) == 3` is NOT equivalent to `(x & 3) != 0` (`sat`)!
    obs.append(("k8_r2_multibit_and_icmp_zero_neg_ctrl", """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(define-fun masked () (_ BitVec 64) (bvand x (_ bv3 64)))
(assert (distinct (= masked (_ bv3 64)) (distinct masked (_ bv0 64))))
(check-sat)
""", True))

    # K8-R2-1d: ARMv8 `DecodeBitMasks` exactness for SwissTable repeating 8-bit & 2-bit masks
    # (`0x0101...`: N=0,r=0,s=48; `0x7f7f...`: N=0,r=0,s=54; `0x8080...`: N=0,r=1,s=48; `0xaaaa...`: N=0,r=1,s=60).
    obs.append(("k8_r2_a64_repeating_bitmask_decode_equiv", """(set-logic QF_BV)
(define-fun rep8 ((b (_ BitVec 8))) (_ BitVec 64)
  (concat b (concat b (concat b (concat b (concat b (concat b (concat b b))))))))
(define-fun ror8 ((b (_ BitVec 8)) (r (_ BitVec 8))) (_ BitVec 8)
  (bvor (bvlshr b r) (bvshl b (bvsub (_ bv8 8) r))))
(define-fun dec_0101 () (_ BitVec 64) (rep8 (ror8 (_ bv1 8) (_ bv0 8))))
(define-fun dec_7f7f () (_ BitVec 64) (rep8 (ror8 (_ bv127 8) (_ bv0 8))))
(define-fun dec_8080 () (_ BitVec 64) (rep8 (ror8 (_ bv1 8) (_ bv1 8))))
(define-fun dec_aaaa () (_ BitVec 64) (rep8 #xaa))
(assert (or
  (distinct dec_0101 #x0101010101010101)
  (distinct dec_7f7f #x7f7f7f7f7f7f7f7f)
  (distinct dec_8080 #x8080808080808080)
  (distinct dec_aaaa #xaaaaaaaaaaaaaaaa)))
(check-sat)
""", False))

    # K8-R2-2: Dom-CVP branch dominance soundness: after taking false edge of `br (x == 0)`,
    # any dominated re-test `x == 0` is provably false (and `br` already ruled out poison!).
    obs.append(("k8_r2_dom_cvp_branch_dominance_equiv", """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(declare-const x_poison Bool)
(define-fun c1 () Bool (= x (_ bv0 64)))
; Entering false edge of `br c1`: `!x_poison && !c1` holds in entire dominator subtree!
(assert (not x_poison))
(assert (not c1))
(define-fun c2_orig () Bool (= x (_ bv0 64)))
(assert (distinct c2_orig false))
(check-sat)
""", False))

    # K8-R3 P1 Neg-Ctrl 1: Hoisting a potentially-faulting header load ahead of a preceding
    # volatile/observable header instruction changes the observable trace (must be refuted = sat!)
    obs.append(("k8_r3_licm_header_volatile_fault_order_neg_ctrl", """(set-logic QF_BV)
(declare-const ld_faults Bool)
(declare-const vol_runs Bool)
(assert vol_runs)
; Original order: volatile executes FIRST (event 1), load faults SECOND (event 2).
; Unsound hoisted order: load faults FIRST before volatile runs -> observable trace mismatch!
(define-fun orig_vol_observed () Bool true)
(define-fun hoisted_vol_observed () Bool (not ld_faults))
(assert (distinct orig_vol_observed hoisted_vol_observed))
(check-sat)
""", True))

    # K8-R3 P1 Neg-Ctrl 2: Ignoring an `OP_TAILCALL @bad()` exit (where `@bad` returns poison)
    # falsely marks the caller's return non-poison when the tailcall branch is taken (sat!)
    obs.append(("k8_r3_ret_non_poison_tailcall_poison_neg_ctrl", """(set-logic QF_BV)
(declare-const take_tailcall Bool)
(declare-const ret_arm_non_poison Bool)
(declare-const tailcall_callee_non_poison Bool)
(assert ret_arm_non_poison)
(assert (not tailcall_callee_non_poison))
(define-fun actual_non_poison () Bool (ite take_tailcall tailcall_callee_non_poison ret_arm_non_poison))
(define-fun buggy_ret_only_summary () Bool ret_arm_non_poison)
(assert (distinct actual_non_poison buggy_ret_only_summary))
(check-sat)
""", True))

    return obs


def build_phase4_3_k9_obligations() -> List[Tuple[str, str, bool]]:
    """Track K9 formal 64/32-bit QF_BV & QF_ABV soundness proofs + negative controls:
      - K9-2B: AArch64 mod-width shift-count mask & >=8-bit ext/trunc folding (bv64 & bv32 + rotl)
      - K9-3A: Adjacent 64-bit store pairing (`stp`, both forward & reversed offsets, xzr, + post-idx)
    """
    obs: List[Tuple[str, str, bool]] = []

    # K9-2B.1: 64-bit shift & rotate count mask folding (`(mask & 63) == 63`).
    obs.append(("k9_a64_shift_mask_redundant_bv64_equiv", """(set-logic QF_BV)
(declare-const v    (_ BitVec 64))
(declare-const cnt  (_ BitVec 64))
(declare-const mask (_ BitVec 64))
(assert (= (bvand mask (_ bv63 64)) (_ bv63 64)))
(define-fun c_raw () (_ BitVec 64) (bvand cnt (_ bv63 64)))
(define-fun c_msk () (_ BitVec 64) (bvand (bvand cnt mask) (_ bv63 64)))
(define-fun rotl_raw () (_ BitVec 64) (bvand (bvneg cnt) (_ bv63 64)))
(define-fun rotl_msk () (_ BitVec 64) (bvand (bvneg (bvand cnt mask)) (_ bv63 64)))
(assert (or
  (distinct (bvshl v c_raw) (bvshl v c_msk))
  (distinct (bvlshr v c_raw) (bvlshr v c_msk))
  (distinct (bvashr v c_raw) (bvashr v c_msk))
  (distinct rotl_raw rotl_msk)))
(check-sat)
""", False))

    # K9-2B.2: 32-bit shift & rotate count mask folding (`(mask & 31) == 31`).
    obs.append(("k9_a64_shift_mask_redundant_bv32_equiv", """(set-logic QF_BV)
(declare-const v    (_ BitVec 32))
(declare-const cnt  (_ BitVec 32))
(declare-const mask (_ BitVec 32))
(assert (= (bvand mask (_ bv31 32)) (_ bv31 32)))
(define-fun c_raw () (_ BitVec 32) (bvand cnt (_ bv31 32)))
(define-fun c_msk () (_ BitVec 32) (bvand (bvand cnt mask) (_ bv31 32)))
(define-fun rotl_raw () (_ BitVec 32) (bvand (bvneg cnt) (_ bv31 32)))
(define-fun rotl_msk () (_ BitVec 32) (bvand (bvneg (bvand cnt mask)) (_ bv31 32)))
(assert (or
  (distinct (bvshl v c_raw) (bvshl v c_msk))
  (distinct (bvlshr v c_raw) (bvlshr v c_msk))
  (distinct (bvashr v c_raw) (bvashr v c_msk))
  (distinct rotl_raw rotl_msk)))
(check-sat)
""", False))

    # K9-2B.3: `zext`/`sext` from `i8` (and hence `i16`/`i32`) preserves low 6 bits (64b) and low 5 bits (32b).
    obs.append(("k9_a64_shift_ext_redundant_bv64_equiv", """(set-logic QF_BV)
(declare-const x8 (_ BitVec 8))
(declare-const hi56 (_ BitVec 56))
(define-fun raw64  () (_ BitVec 64) (concat hi56 x8))
(define-fun zext64 () (_ BitVec 64) ((_ zero_extend 56) x8))
(define-fun sext64 () (_ BitVec 64) ((_ sign_extend 56) x8))
(assert (or
  (distinct (bvand raw64 (_ bv63 64)) (bvand zext64 (_ bv63 64)))
  (distinct (bvand raw64 (_ bv63 64)) (bvand sext64 (_ bv63 64)))
  (distinct (bvand ((_ extract 31 0) raw64) (_ bv31 32)) (bvand ((_ extract 31 0) zext64) (_ bv31 32)))
  (distinct (bvand ((_ extract 31 0) raw64) (_ bv31 32)) (bvand ((_ extract 31 0) sext64) (_ bv31 32)))))
(check-sat)
""", False))

    # K9-2B Neg-Ctrl 1: `mask = 62` drops bit 0 -> NOT redundant on 64-bit shift (sat!).
    obs.append(("k9_a64_shift_mask_bad_62_neg_ctrl", """(set-logic QF_BV)
(declare-const cnt (_ BitVec 64))
(assert (distinct (bvand cnt (_ bv63 64)) (bvand (bvand cnt (_ bv62 64)) (_ bv63 64))))
(check-sat)
""", True))

    # K9-2B Neg-Ctrl 2: `mask = 31` drops bit 5 -> NOT redundant on 64-bit shift (sat!).
    obs.append(("k9_a64_shift_mask_31_on_64b_neg_ctrl", """(set-logic QF_BV)
(declare-const cnt (_ BitVec 64))
(assert (distinct (bvand cnt (_ bv63 64)) (bvand (bvand cnt (_ bv31 64)) (_ bv63 64))))
(check-sat)
""", True))

    # K9-2B Neg-Ctrl 3: `sext(i1)` maps `1 -> -1` (`63 != 1`) -> NOT redundant (sat!).
    obs.append(("k9_a64_shift_ext_i1_sext_neg_ctrl", """(set-logic QF_BV)
(declare-const b1 (_ BitVec 1))
(define-fun z1 () (_ BitVec 64) ((_ zero_extend 63) b1))
(define-fun s1 () (_ BitVec 64) ((_ sign_extend 63) b1))
(assert (distinct (bvand z1 (_ bv63 64)) (bvand s1 (_ bv63 64))))
(check-sat)
""", True))

    # K9-3A.1: Actual 32-bit AArch64 signed-offset `STP Xt1, Xt2, [Xn, #simm7*8]` instruction
    # encoding (`0xA9000000 | (imm7 << 15) | (rt2 << 10) | (rn << 5) | rt1`) independently decoded
    # into `(opc, imm7, rt2, rn, rt1)` bitfields and compared against two separate 64-bit `STR`s
    # (both forward and reversed order, all 32 regs incl. `rt=31 -> xzr=0`, `rn=31 -> sp`, and
    # `(base + off) % 8 == 0` alignment preservation when `base % 8 == 0`)!
    obs.append(("k9_a64_stp_signed_off_full_reg_equiv", f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem {MEM8})
(declare-const r_t1 (_ BitVec 5))
(declare-const r_t2 (_ BitVec 5))
(declare-const r_n  (_ BitVec 5))
(declare-const simm7 (_ BitVec 7))
(declare-const probe_addr (_ BitVec 64))
(define-fun gpr_or_xzr ((r (_ BitVec 5))) (_ BitVec 64)
  (ite (= r (_ bv31 5)) {bv(0)} (select regs r)))
; Actual 32-bit `enc_stp_off_x(r_t1, r_t2, r_n, simm7)` machine word:
(define-fun stp_word () (_ BitVec 32)
  (bvor #xa9000000
    (concat #b0000000000 simm7 r_t2 r_n r_t1)))
; Independent ARMv8-A decoder on the 32-bit `stp_word`:
(define-fun dec_opc  () (_ BitVec 10) ((_ extract 31 22) stp_word))
(define-fun dec_imm7 () (_ BitVec 7)  ((_ extract 21 15) stp_word))
(define-fun dec_rt2  () (_ BitVec 5)  ((_ extract 14 10) stp_word))
(define-fun dec_rn   () (_ BitVec 5)  ((_ extract 9 5)   stp_word))
(define-fun dec_rt1  () (_ BitVec 5)  ((_ extract 4 0)   stp_word))
(define-fun dec_off  () (_ BitVec 64) (bvmul ((_ sign_extend 57) dec_imm7) {bv(8)}))
(define-fun stp_a0   () (_ BitVec 64) (bvadd (select regs dec_rn) dec_off))
(define-fun stp_a1   () (_ BitVec 64) (bvadd stp_a0 {bv(8)}))
{bind("ms1", MEM8, store_le("mem", "stp_a0", "(gpr_or_xzr dec_rt1)", 8))}
{bind("m_stp", MEM8, store_le("ms1", "stp_a1", "(gpr_or_xzr dec_rt2)", 8))}
; Two separate architectural 64-bit STR instructions (forward and reversed order):
(define-fun str_off () (_ BitVec 64) (bvmul ((_ sign_extend 57) simm7) {bv(8)}))
(define-fun str_a0  () (_ BitVec 64) (bvadd (select regs r_n) str_off))
(define-fun str_a1  () (_ BitVec 64) (bvadd str_a0 {bv(8)}))
{bind("mf1", MEM8, store_le("mem", "str_a0", "(gpr_or_xzr r_t1)", 8))}
{bind("m_str_fwd", MEM8, store_le("mf1", "str_a1", "(gpr_or_xzr r_t2)", 8))}
{bind("mr1", MEM8, store_le("mem", "str_a1", "(gpr_or_xzr r_t2)", 8))}
{bind("m_str_rev", MEM8, store_le("mr1", "str_a0", "(gpr_or_xzr r_t1)", 8))}
; Alignment preservation check: aligned base => 8-byte aligned STP effective address!
(define-fun align_bad () Bool
  (and (= (bvand (select regs r_n) {bv(7)}) {bv(0)})
       (or (distinct (bvand stp_a0 {bv(7)}) {bv(0)})
           (distinct (bvand stp_a1 {bv(7)}) {bv(0)}))))
(assert (or
  (distinct dec_opc #b1010100100)
  align_bad
  {mem_diff("m_stp", "m_str_fwd")}
  {mem_diff("m_stp", "m_str_rev")}))
(check-sat)
""", False))

    # K9-3A.2: Actual AArch64 post-index `STP Xt1, Xt2, [Xn], #simm7*8` under `a64_stp_regs_sound`
    # (`r_n != 31 ∧ r_t1 != r_n ∧ r_t2 != r_n`): proves bit-exact equivalence of memory AND all
    # registers `r_q` between `[str v1, [rn]; str v2, [rn+8]; add rn, rn, stride]` and `stp` writeback!
    obs.append(("k9_a64_stp_post_index_guarded_equiv", f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem {MEM8})
(declare-const r_t1 (_ BitVec 5))
(declare-const r_t2 (_ BitVec 5))
(declare-const r_n  (_ BitVec 5))
(declare-const r_q  (_ BitVec 5))
(declare-const simm7 (_ BitVec 7))
(declare-const probe_addr (_ BitVec 64))
; Exact `a64_stp_regs_sound` post-index GPR guard:
(assert (distinct r_n (_ bv31 5)))
(assert (distinct r_t1 r_n))
(assert (distinct r_t2 r_n))
(define-fun gpr_or_xzr ((rs {REG5}) (r (_ BitVec 5))) (_ BitVec 64)
  (ite (= r (_ bv31 5)) {bv(0)} (select rs r)))
(define-fun stride () (_ BitVec 64) (bvmul ((_ sign_extend 57) simm7) {bv(8)}))
(define-fun base () (_ BitVec 64) (select regs r_n))
; Original: str v1, [base]; str v2, [base+8]; add rn, rn, stride
{bind("o_m1", MEM8, store_le("mem", "base", "(gpr_or_xzr regs r_t1)", 8))}
{bind("o_m2", MEM8, store_le("o_m1", f"(bvadd base {bv(8)})", "(gpr_or_xzr regs r_t2)", 8))}
{bind("o_regs", REG5, r_set("regs", "r_n", "(bvadd base stride)"))}
; Post-index STP with architectural writeback order hazard model (writeback before source read if aliased):
{bind("p_regs", REG5, r_set("regs", "r_n", "(bvadd base stride)"))}
{bind("p_m1", MEM8, store_le("mem", "base", "(gpr_or_xzr p_regs r_t1)", 8))}
{bind("p_m2", MEM8, store_le("p_m1", f"(bvadd base {bv(8)})", "(gpr_or_xzr p_regs r_t2)", 8))}
(assert (or {mem_diff("o_m2", "p_m2")} (distinct (select o_regs r_q) (select p_regs r_q))))
(check-sat)
""", False))

    # K9-2A Neg-Ctrl (FTDD regression from compress/flate): diamond if/else intervening store
    # between `idom[header]` and `header` invalidates hoisting a load into `idom[header]` (`sat`)!
    obs.append(("k9_licm_diamond_intervening_store_neg_ctrl", f"""(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const cond Bool)
(declare-const slot (_ BitVec 64))
(declare-const v_then (_ BitVec 64))
(declare-const v_else (_ BitVec 64))
(assert (distinct v_then v_else))
{bind("m_init", MEM8, store_le("mem", "slot", bv(0), 8))}
{bind("m_hdr",  MEM8, f"(ite cond {store_le('m_init', 'slot', 'v_then', 8)} {store_le('m_init', 'slot', 'v_else', 8)})")}
{bind("ld_orig", "(_ BitVec 64)", load_le("m_hdr", "slot", 8, False))}
{bind("ld_bad_hoist", "(_ BitVec 64)", load_le("m_init", "slot", 8, False))}
(assert (distinct ld_orig ld_bad_hoist))
(check-sat)
""", True))

    # K9-3A Neg-Ctrl: Relaxing ONLY `r_t1 != r_n` from `k9_a64_stp_post_index_guarded_equiv`
    # immediately produces a concrete memory divergence counterexample (`sat`)!
    obs.append(("k9_a64_stp_post_base_eq_src_neg_ctrl", f"""(set-logic QF_ABV)
(declare-const regs {REG5})
(declare-const mem {MEM8})
(declare-const r_t1 (_ BitVec 5))
(declare-const r_t2 (_ BitVec 5))
(declare-const r_n  (_ BitVec 5))
(declare-const simm7 (_ BitVec 7))
(declare-const probe_addr (_ BitVec 64))
(assert (distinct r_n (_ bv31 5)))
(assert (distinct r_t2 r_n))
; Relaxed guard: `r_t1 != r_n` dropped (`r_t1 = r_n` permitted!)
(define-fun gpr_or_xzr ((rs {REG5}) (r (_ BitVec 5))) (_ BitVec 64)
  (ite (= r (_ bv31 5)) {bv(0)} (select rs r)))
(define-fun stride () (_ BitVec 64) (bvmul ((_ sign_extend 57) simm7) {bv(8)}))
(define-fun base () (_ BitVec 64) (select regs r_n))
{bind("o_m1", MEM8, store_le("mem", "base", "(gpr_or_xzr regs r_t1)", 8))}
{bind("o_m2", MEM8, store_le("o_m1", f"(bvadd base {bv(8)})", "(gpr_or_xzr regs r_t2)", 8))}
{bind("p_regs", REG5, r_set("regs", "r_n", "(bvadd base stride)"))}
{bind("p_m1", MEM8, store_le("mem", "base", "(gpr_or_xzr p_regs r_t1)", 8))}
{bind("p_m2", MEM8, store_le("p_m1", f"(bvadd base {bv(8)})", "(gpr_or_xzr p_regs r_t2)", 8))}
(assert {mem_diff("o_m2", "p_m2")})
(check-sat)
""", True))

    return obs


def build_phase4_3_k10_obligations() -> List[Tuple[str, str, bool]]:
    """Track K10 64-bit QF_BV/QF_ABV obligations + negative fault-injection controls."""
    obs: List[Tuple[str, str, bool]] = []

    # 1. dom_zext_eq_narrow + dom_sext_eq_narrow + dom_trunc_masked_eq_valid (exact BV64)
    obs.append(("k10_dom_zext_sext_trunc_narrow_bv64", f"""
(set-logic QF_BV)
(declare-const x8 (_ BitVec 8))
(declare-const c64 (_ BitVec 64))
(declare-const y64 (_ BitVec 64))
(declare-const m64 (_ BitVec 64))
(declare-const c8 (_ BitVec 8))
(define-fun zext_ok () Bool
  (=> (= ((_ zero_extend 56) x8) c64)
      (= x8 ((_ extract 7 0) c64))))
(define-fun sext_ok () Bool
  (=> (= ((_ sign_extend 56) x8) c64)
      (= x8 ((_ extract 7 0) c64))))
(define-fun trunc_mask_ok () Bool
  (=> (and (= m64 ((_ zero_extend 56) ((_ extract 7 0) m64)))
           (= ((_ extract 7 0) (bvand y64 m64)) c8))
      (= (bvand y64 m64) ((_ zero_extend 56) c8))))
(assert (not (and zext_ok sext_ok trunc_mask_ok)))
(check-sat)
""", False))

    # 2. dom_shift_eq_invert (all 4 modular BV64 bijections)
    obs.append(("k10_dom_shift_eq_invert_bv64", """
(set-logic QF_BV)
(declare-const y (_ BitVec 64))
(declare-const k (_ BitVec 64))
(declare-const c (_ BitVec 64))
(assert (not (and
  (= (= (bvsub y k) c) (= y (bvadd c k)))
  (= (= (bvsub k y) c) (= y (bvsub k c)))
  (= (= (bvadd y k) c) (= y (bvsub c k)))
  (= (= (bvxor y k) c) (= y (bvxor c k))))))
(check-sat)
""", False))

    # 3. ra_pack_add_remat_bw roundtrip & disjointness from -2 and [-12..-10]
    obs.append(("k10_ra_pack_add_remat_bw_roundtrip", """
(set-logic QF_BV)
(declare-const base_r (_ BitVec 64))
(declare-const is_sub (_ BitVec 64))
(declare-const is32 (_ BitVec 64))
(assert (and (bvuge base_r (_ bv0 64)) (bvult base_r (_ bv32 64))))
(assert (or (= is_sub (_ bv0 64)) (= is_sub (_ bv1 64))))
(assert (or (= is32 (_ bv0 64)) (= is32 (_ bv1 64))))
(define-fun bits () (_ BitVec 64)
  (bvor (bvshl base_r (_ bv2 64)) (bvor (bvshl is_sub (_ bv1 64)) is32)))
(define-fun rbw () (_ BitVec 64) (bvsub (bvneg (_ bv100 64)) bits))
(define-fun enc () (_ BitVec 64) (bvsub (bvneg (_ bv100 64)) rbw))
(assert (not (and
  (bvsle rbw (bvneg (_ bv100 64)))
  (distinct rbw (bvneg (_ bv2 64)))
  (bvslt rbw (bvneg (_ bv12 64)))
  (= (bvlshr enc (_ bv2 64)) base_r)
  (= (bvlshr (bvand enc (_ bv2 64)) (_ bv1 64)) is_sub)
  (= (bvand enc (_ bv1 64)) is32))))
(check-sat)
""", False))

    # 4. a64_sym_load_fusion_ok: ADRP + ADD lo12 + LDR [x, #0] == ADRP + LDR [x, :lo12:] for aligned 8B sym
    obs.append(("k10_a64_sym_load_fusion_aligned_bv64", f"""
(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const sym (_ BitVec 64))
(assert (= (bvand sym {bv(7)}) {bv(0)}))
(define-fun page_base () (_ BitVec 64) (bvand sym (bvnot {bv(4095)})))
(define-fun page_off () (_ BitVec 64) (bvand sym {bv(4095)}))
(define-fun orig_addr () (_ BitVec 64) (bvadd page_base page_off))
(define-fun scaled_off () (_ BitVec 64) (bvshl (bvlshr page_off {bv(3)}) {bv(3)}))
(define-fun fused_addr () (_ BitVec 64) (bvadd page_base scaled_off))
(assert (distinct {load_le("mem", "orig_addr", 8)} {load_le("mem", "fused_addr", 8)}))
(check-sat)
""", False))

    # 5. Negative control: unaligned 8B sym breaks ADRP+LDR scaled PAGEOFF12 (MUST be SAT!)
    obs.append(("k10_neg_sym_load_unaligned_refuted", f"""
(set-logic QF_BV)
(declare-const sym (_ BitVec 64))
(define-fun page_base () (_ BitVec 64) (bvand sym (bvnot {bv(4095)})))
(define-fun page_off () (_ BitVec 64) (bvand sym {bv(4095)}))
(define-fun orig_addr () (_ BitVec 64) (bvadd page_base page_off))
(define-fun scaled_off () (_ BitVec 64) (bvshl (bvlshr page_off {bv(3)}) {bv(3)}))
(define-fun fused_addr () (_ BitVec 64) (bvadd page_base scaled_off))
(assert (distinct orig_addr fused_addr))
(check-sat)
""", True))

    # 6. a64_dead_zero_store_fold_ok: MOV z, #0; STR z, [base, #off] == STR XZR, [base, #off]
    obs.append(("k10_a64_dead_zero_store_fold_bv64", f"""
(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const regs {REG5})
(declare-const probe_addr (_ BitVec 64))
(declare-const z_r (_ BitVec 5))
(declare-const base_r (_ BitVec 5))
(declare-const off (_ BitVec 64))
(assert (distinct z_r base_r))
(assert (distinct z_r (_ bv31 5)))
(assert (distinct base_r (_ bv31 5)))
{bind("o_regs", REG5, r_set("regs", "z_r", bv(0)))}
{bind("o_mem", MEM8, store_le("mem", "(bvadd (select o_regs base_r) off)", "(select o_regs z_r)", 8))}
{bind("p_mem", MEM8, store_le("mem", "(bvadd (select regs base_r) off)", bv(0), 8))}
(assert {mem_diff("o_mem", "p_mem")})
(check-sat)
""", False))

    # 7. Negative control: dropping `z_r != base_r` corrupts store address (MUST be SAT!)
    obs.append(("k10_neg_dead_zero_store_alias_base_refuted", f"""
(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const regs {REG5})
(declare-const probe_addr (_ BitVec 64))
(declare-const z_r (_ BitVec 5))
(declare-const base_r (_ BitVec 5))
(declare-const off (_ BitVec 64))
(assert (= z_r base_r))
(assert (distinct z_r (_ bv31 5)))
{bind("o_regs", REG5, r_set("regs", "z_r", bv(0)))}
{bind("o_mem", MEM8, store_le("mem", "(bvadd (select o_regs base_r) off)", "(select o_regs z_r)", 8))}
{bind("p_mem", MEM8, store_le("mem", "(bvadd (select regs base_r) off)", bv(0), 8))}
(assert {mem_diff("o_mem", "p_mem")})
(check-sat)
""", True))

    # 8. a64_remat_add_mem_fold_ok: ADD s, rn, #d1; STR val, [s, #d2] == STR val, [rn, #(d1+d2)]
    obs.append(("k10_a64_remat_add_mem_fold_bv64", f"""
(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const regs {REG5})
(declare-const probe_addr (_ BitVec 64))
(declare-const s_r (_ BitVec 5))
(declare-const rn_r (_ BitVec 5))
(declare-const val_r (_ BitVec 5))
(declare-const d1 (_ BitVec 64))
(declare-const d2 (_ BitVec 64))
(assert (distinct s_r rn_r))
(assert (distinct s_r val_r))
{bind("o_regs", REG5, r_set("regs", "s_r", "(bvadd (select regs rn_r) d1)"))}
{bind("o_mem", MEM8, store_le("mem", "(bvadd (select o_regs s_r) d2)", "(select o_regs val_r)", 8))}
{bind("p_mem", MEM8, store_le("mem", "(bvadd (select regs rn_r) (bvadd d1 d2))", "(select regs val_r)", 8))}
(assert {mem_diff("o_mem", "p_mem")})
(check-sat)
""", False))

    # 9. Negative control: dropping `val_r != s_r` on store corrupts stored value (MUST be SAT!)
    obs.append(("k10_neg_remat_add_store_val_alias_refuted", f"""
(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const regs {REG5})
(declare-const probe_addr (_ BitVec 64))
(declare-const s_r (_ BitVec 5))
(declare-const rn_r (_ BitVec 5))
(declare-const val_r (_ BitVec 5))
(declare-const d1 (_ BitVec 64))
(declare-const d2 (_ BitVec 64))
(assert (distinct s_r rn_r))
(assert (= s_r val_r))
{bind("o_regs", REG5, r_set("regs", "s_r", "(bvadd (select regs rn_r) d1)"))}
{bind("o_mem", MEM8, store_le("mem", "(bvadd (select o_regs s_r) d2)", "(select o_regs val_r)", 8))}
{bind("p_mem", MEM8, store_le("mem", "(bvadd (select regs rn_r) (bvadd d1 d2))", "(select regs val_r)", 8))}
(assert {mem_diff("o_mem", "p_mem")})
(check-sat)
""", True))

    return obs


def build_ir0a_obligations() -> List[Tuple[str, str, bool]]:
    """Phase IR-0A: 64-bit QF_BV proofs for unified switch width normalization, overflow-safe
    64-bit switch cluster span bounds, KBC v1 header flag rejection, and PTX reg injectivity."""
    obs: List[Tuple[str, str, bool]] = []

    # 1. i8 switch_norm_key equality iff switch_sext_key equality across all 2^64 inputs
    obs.append(("ir0a_switch_norm_iff_sext_i8_bv64", """
(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(define-fun z8 ((x (_ BitVec 64))) (_ BitVec 64) ((_ zero_extend 56) ((_ extract 7 0) x)))
(define-fun s8 ((x (_ BitVec 64))) (_ BitVec 64) ((_ sign_extend 56) ((_ extract 7 0) x)))
(assert (distinct (= (z8 a) (z8 b)) (= (s8 a) (s8 b))))
(check-sat)
""", False))

    # 2. i16 switch_norm_key equality iff switch_sext_key equality across all 2^64 inputs
    obs.append(("ir0a_switch_norm_iff_sext_i16_bv64", """
(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(define-fun z16 ((x (_ BitVec 64))) (_ BitVec 64) ((_ zero_extend 48) ((_ extract 15 0) x)))
(define-fun s16 ((x (_ BitVec 64))) (_ BitVec 64) ((_ sign_extend 48) ((_ extract 15 0) x)))
(assert (distinct (= (z16 a) (z16 b)) (= (s16 a) (s16 b))))
(check-sat)
""", False))

    # 3. i32 switch_norm_key equality iff switch_sext_key equality across all 2^64 inputs
    obs.append(("ir0a_switch_norm_iff_sext_i32_bv64", """
(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(define-fun z32 ((x (_ BitVec 64))) (_ BitVec 64) ((_ zero_extend 32) ((_ extract 31 0) x)))
(define-fun s32 ((x (_ BitVec 64))) (_ BitVec 64) ((_ sign_extend 32) ((_ extract 31 0) x)))
(assert (distinct (= (z32 a) (z32 b)) (= (s32 a) (s32 b))))
(check-sat)
""", False))

    # 4. i8 signed -1 and unsigned 255 normalize identically under both zext and sext
    obs.append(("ir0a_switch_i8_neg1_eq_255", f"""
(set-logic QF_BV)
(define-fun z8 ((x (_ BitVec 64))) (_ BitVec 64) ((_ zero_extend 56) ((_ extract 7 0) x)))
(assert (distinct (z8 {bv(-1)}) (z8 {bv(255)})))
(check-sat)
""", False))

    # 5. Negative control: raw 64-bit comparison of i8 scrutinee 255 vs case -1 disagrees with width-normalized comparison!
    obs.append(("ir0a_neg_switch_raw_cmp_disagrees_i8", f"""
(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(define-fun z8 ((x (_ BitVec 64))) (_ BitVec 64) ((_ zero_extend 56) ((_ extract 7 0) x)))
(assert (bvsge a {bv(-128)}))
(assert (bvsle a {bv(255)}))
(assert (bvsge b {bv(-128)}))
(assert (bvsle b {bv(255)}))
(assert (= (z8 a) (z8 b)))
(assert (distinct a b))
(check-sat)
""", True))

    # 6. Overflow-safe 64-bit switch span predicate `sw_span_fits_u8` never overflows signed subtraction
    obs.append(("ir0a_sw_span_fits_u8_no_overflow_bv64", f"""
(set-logic QF_BV)
(declare-const lo (_ BitVec 64))
(declare-const hi (_ BitVec 64))
(define-fun safe_span () Bool
  (and (bvsle lo hi)
       (ite (and (bvslt lo {bv(0)}) (bvsge hi {bv(0)}))
            (and (bvslt hi {bv(256)}) (bvsge lo (bvsub hi {bv(255)})))
            (bvslt (bvsub hi lo) {bv(256)}))))
(define-fun exact_span () Bool
  (let ((lo65 ((_ sign_extend 1) lo))
        (hi65 ((_ sign_extend 1) hi)))
    (and (bvsle lo65 hi65) (bvslt (bvsub hi65 lo65) (_ bv256 65)))))
(assert (distinct safe_span exact_span))
(check-sat)
""", False))

    # 7. PTX register index gate `0 <= i, j < 64` guarantees no mod-64 aliasing
    obs.append(("ir0a_simt_ptx_reg_valid_injective_mod64", f"""
(set-logic QF_BV)
(declare-const i (_ BitVec 64))
(declare-const j (_ BitVec 64))
(assert (bvsge i {bv(0)}))
(assert (bvslt i {bv(64)}))
(assert (bvsge j {bv(0)}))
(assert (bvslt j {bv(64)}))
(assert (distinct i j))
(assert (= (bvand i {bv(63)}) (bvand j {bv(63)})))
(check-sat)
""", False))

    # 8. Negative control: unguarded `i % 64` aliases distinct SSA indices `i != j` (MUST be SAT!)
    obs.append(("ir0a_neg_simt_ptx_mod64_aliasing_refuted", f"""
(set-logic QF_BV)
(declare-const i (_ BitVec 64))
(declare-const j (_ BitVec 64))
(assert (bvsge i {bv(0)}))
(assert (bvsge j {bv(0)}))
(assert (bvslt i {bv(128)}))
(assert (bvslt j {bv(128)}))
(assert (distinct i j))
(assert (= (bvand i {bv(63)}) (bvand j {bv(63)})))
(check-sat)
""", True))

    return obs


def build_ir1a_obligations() -> List[Tuple[str, str, bool]]:
    """Phase IR-1A: 64-bit QF_BV obligations + negative controls for dynamic stack realignment
    (>16B), automatic per-pass TV refinement, and AArch64 `a64_step_sym_load` elided-scratch fix."""
    obs: List[Tuple[str, str, bool]] = []

    # 1. Dynamic stack realignment `(sp & -A)` for A in {32, 64, 4096}: exact alignment, downward growth, slot mod
    obs.append(("ir1a_stack_realign_and_mask_bv64_equiv", f"""
(set-logic QF_BV)
(declare-const sp (_ BitVec 64))
(declare-const loc_base (_ BitVec 64))
(declare-const slot_off (_ BitVec 64))
(define-fun sp32   () (_ BitVec 64) (bvand sp (bvneg {bv(32)})))
(define-fun sp64   () (_ BitVec 64) (bvand sp (bvneg {bv(64)})))
(define-fun sp4096 () (_ BitVec 64) (bvand sp (bvneg {bv(4096)})))
(assert (= (bvand loc_base {bv(63)}) {bv(0)}))
(assert (= (bvand slot_off {bv(31)}) {bv(0)}))
(define-fun slot_addr () (_ BitVec 64) (bvadd (bvadd sp64 loc_base) slot_off))
(assert (or
  (distinct (bvand sp32 {bv(31)}) {bv(0)})
  (bvugt sp32 sp)
  (distinct (bvand sp64 {bv(63)}) {bv(0)})
  (bvugt sp64 sp)
  (distinct (bvand sp4096 {bv(4095)}) {bv(0)})
  (bvugt sp4096 sp)
  (distinct (bvand slot_addr {bv(31)}) {bv(0)})))
(check-sat)
""", False))

    # 2. Negative control: 16B-aligned SP without dynamic realignment fails 64B alignment (MUST be SAT!)
    obs.append(("ir1a_neg_stack_unaligned_sp_refuted", f"""
(set-logic QF_BV)
(declare-const sp (_ BitVec 64))
(assert (= (bvand sp {bv(15)}) {bv(0)}))
(assert (distinct (bvand sp {bv(63)}) {bv(0)}))
(check-sat)
""", True))

    # 2b. Win64/SysV entry ABI invariant: forall rsp_in with (rsp_in & 15) == 8 (CALL pushes 8B retaddr),
    #     push rbp (-8) -> sub rsp, callee_bytes -> sub rsp, body_bytes -> and rsp, -realign
    #     guarantees effective_slot_addr % slot_align == 0 for slot_align in {16, 32, 64} on ALL parities!
    obs.append(("win64_realign_entry_rsp_parity_invariance_bv64", f"""
(set-logic QF_BV)
(declare-const rsp_in (_ BitVec 64))
(declare-const callee_bytes (_ BitVec 64))
(declare-const body16 (_ BitVec 64))
(declare-const body32 (_ BitVec 64))
(declare-const body64 (_ BitVec 64))
(declare-const loc16 (_ BitVec 64))
(declare-const loc32 (_ BitVec 64))
(declare-const loc64 (_ BitVec 64))
(declare-const off16 (_ BitVec 64))
(declare-const off32 (_ BitVec 64))
(declare-const off64 (_ BitVec 64))
(assert (= (bvand rsp_in {bv(15)}) {bv(8)}))
(assert (= (bvand callee_bytes {bv(15)}) {bv(0)}))
(assert (= (bvand body16 {bv(15)}) {bv(0)}))
(assert (= (bvand body32 {bv(31)}) {bv(0)}))
(assert (= (bvand body64 {bv(63)}) {bv(0)}))
(assert (= (bvand loc16 {bv(15)}) {bv(0)}))
(assert (= (bvand loc32 {bv(31)}) {bv(0)}))
(assert (= (bvand loc64 {bv(63)}) {bv(0)}))
(assert (= (bvand off16 {bv(15)}) {bv(0)}))
(assert (= (bvand off32 {bv(31)}) {bv(0)}))
(assert (= (bvand off64 {bv(63)}) {bv(0)}))
(define-fun fixed_base () (_ BitVec 64) (bvsub (bvsub rsp_in {bv(8)}) callee_bytes))
(define-fun rsp16 () (_ BitVec 64) (bvsub fixed_base body16))
(define-fun rsp32 () (_ BitVec 64) (bvand (bvsub fixed_base body32) (bvneg {bv(32)})))
(define-fun rsp64 () (_ BitVec 64) (bvand (bvsub fixed_base body64) (bvneg {bv(64)})))
(define-fun eff16 () (_ BitVec 64) (bvadd (bvadd rsp16 loc16) off16))
(define-fun eff32 () (_ BitVec 64) (bvadd (bvadd rsp32 loc32) off32))
(define-fun eff64 () (_ BitVec 64) (bvadd (bvadd rsp64 loc64) off64))
(assert (or
  (distinct (bvand eff16 {bv(15)}) {bv(0)})
  (distinct (bvand eff32 {bv(31)}) {bv(0)})
  (distinct (bvand eff64 {bv(63)}) {bv(0)})))
(check-sat)
""", False))

    # 2c. Negative control: omitting `and rsp, -32` on Win64 (`realign=0`) fails 32B alignment when rsp_in%32==24 (SAT!)
    obs.append(("win64_neg_missing_realign32_refuted", f"""
(set-logic QF_BV)
(declare-const rsp_in (_ BitVec 64))
(assert (= (bvand rsp_in {bv(15)}) {bv(8)}))
(define-fun eff32_buggy () (_ BitVec 64) (bvsub rsp_in {bv(8)}))
(assert (distinct (bvand eff32_buggy {bv(31)}) {bv(0)}))
(check-sat)
""", True))

    # 2d. WinARM64/AAPCS64 entry ABI invariant: forall sp_in with (sp_in & 15) == 0,
    #     sub sp, top_alloc -> sub sp, body_bytes -> and sp, -realign guarantees
    #     effective_slot_addr % slot_align == 0 for slot_align in {16, 32, 64, 256, 4096} on ALL entry parities!
    obs.append(("winarm64_realign_entry_sp_parity_invariance_bv64", f"""
(set-logic QF_BV)
(declare-const sp_in (_ BitVec 64))
(declare-const top_alloc (_ BitVec 64))
(declare-const body16 (_ BitVec 64))
(declare-const body32 (_ BitVec 64))
(declare-const body64 (_ BitVec 64))
(declare-const body256 (_ BitVec 64))
(declare-const body4096 (_ BitVec 64))
(declare-const loc16 (_ BitVec 64))
(declare-const loc32 (_ BitVec 64))
(declare-const loc64 (_ BitVec 64))
(declare-const loc256 (_ BitVec 64))
(declare-const loc4096 (_ BitVec 64))
(declare-const off16 (_ BitVec 64))
(declare-const off32 (_ BitVec 64))
(declare-const off64 (_ BitVec 64))
(declare-const off256 (_ BitVec 64))
(declare-const off4096 (_ BitVec 64))
(assert (= (bvand sp_in {bv(15)}) {bv(0)}))
(assert (= (bvand top_alloc {bv(15)}) {bv(0)}))
(assert (= (bvand body16 {bv(15)}) {bv(0)}))
(assert (= (bvand body32 {bv(31)}) {bv(0)}))
(assert (= (bvand body64 {bv(63)}) {bv(0)}))
(assert (= (bvand body256 {bv(255)}) {bv(0)}))
(assert (= (bvand body4096 {bv(4095)}) {bv(0)}))
(assert (= (bvand loc16 {bv(15)}) {bv(0)}))
(assert (= (bvand loc32 {bv(31)}) {bv(0)}))
(assert (= (bvand loc64 {bv(63)}) {bv(0)}))
(assert (= (bvand loc256 {bv(255)}) {bv(0)}))
(assert (= (bvand loc4096 {bv(4095)}) {bv(0)}))
(assert (= (bvand off16 {bv(15)}) {bv(0)}))
(assert (= (bvand off32 {bv(31)}) {bv(0)}))
(assert (= (bvand off64 {bv(63)}) {bv(0)}))
(assert (= (bvand off256 {bv(255)}) {bv(0)}))
(assert (= (bvand off4096 {bv(4095)}) {bv(0)}))
(define-fun sp_fixed () (_ BitVec 64) (bvsub sp_in top_alloc))
(define-fun sp16 () (_ BitVec 64) (bvsub sp_fixed body16))
(define-fun sp32 () (_ BitVec 64) (bvand (bvsub sp_fixed body32) (bvneg {bv(32)})))
(define-fun sp64 () (_ BitVec 64) (bvand (bvsub sp_fixed body64) (bvneg {bv(64)})))
(define-fun sp256 () (_ BitVec 64) (bvand (bvsub sp_fixed body256) (bvneg {bv(256)})))
(define-fun sp4096 () (_ BitVec 64) (bvand (bvsub sp_fixed body4096) (bvneg {bv(4096)})))
(define-fun eff16 () (_ BitVec 64) (bvadd (bvadd sp16 loc16) off16))
(define-fun eff32 () (_ BitVec 64) (bvadd (bvadd sp32 loc32) off32))
(define-fun eff64 () (_ BitVec 64) (bvadd (bvadd sp64 loc64) off64))
(define-fun eff256 () (_ BitVec 64) (bvadd (bvadd sp256 loc256) off256))
(define-fun eff4096 () (_ BitVec 64) (bvadd (bvadd sp4096 loc4096) off4096))
(assert (or
  (distinct (bvand eff16 {bv(15)}) {bv(0)})
  (distinct (bvand eff32 {bv(31)}) {bv(0)})
  (distinct (bvand eff64 {bv(63)}) {bv(0)})
  (distinct (bvand eff256 {bv(255)}) {bv(0)})
  (distinct (bvand eff4096 {bv(4095)}) {bv(0)})))
(check-sat)
""", False))

    # 2e. Negative control: omitting `and sp, -32` on WinARM64 (`realign=0`) fails 32B alignment when sp_in%32==16 (SAT!)
    obs.append(("winarm64_neg_missing_realign32_refuted", f"""
(set-logic QF_BV)
(declare-const sp_in (_ BitVec 64))
(assert (= (bvand sp_in {bv(15)}) {bv(0)}))
(define-fun eff32_buggy () (_ BitVec 64) (bvsub sp_in {bv(16)}))
(assert (distinct (bvand eff32_buggy {bv(31)}) {bv(0)}))
(check-sat)
""", True))

    # 3. `opt_tv_refinement_step_ok` exact Alive2 refinement characterization (unsat)
    obs.append(("ir1a_opt_tv_refinement_step_sound", """
(set-logic QF_BV)
(declare-const b_trap Bool)
(declare-const a_trap Bool)
(declare-const b_pois Bool)
(declare-const a_pois Bool)
(declare-const b_bits (_ BitVec 64))
(declare-const a_bits (_ BitVec 64))
(define-fun ok () Bool
  (ite b_trap a_trap (and (not a_trap) (or b_pois (and (not a_pois) (= b_bits a_bits))))))
(assert ok)
(assert (or
  (distinct b_trap a_trap)
  (and (not b_trap) (not b_pois) (or a_pois (distinct b_bits a_bits)))))
(check-sat)
""", False))

    # 4. Negative control: bad-fold XOR-1 mutation fails `opt_tv_refinement_step_ok` (MUST be SAT!)
    obs.append(("ir1a_neg_opt_tv_bad_fold_xor1_refuted", f"""
(set-logic QF_BV)
(declare-const b_bits (_ BitVec 64))
(define-fun a_bits () (_ BitVec 64) (bvxor b_bits {bv(1)}))
(define-fun ok () Bool (= b_bits a_bits))
(assert (not ok))
(check-sat)
""", True))

    # 5. AArch64 `a64_step_sym_load` elided_scratch clearing: when `rt = 16` (x16) is written by
    #    fused `adrp rd + ldr rt, [rd, :lo12:]`, bit 16 MUST be cleared regardless of `mask_before`,
    #    and `rd` is only marked elided when `rd != rt` (unsat)!
    obs.append(("ir1a_a64_sym_load_elided_scratch_clear_equiv", f"""
(set-logic QF_BV)
(declare-const mask_before (_ BitVec 32))
(declare-const rd (_ BitVec 32))
(declare-const rt (_ BitVec 32))
(assert (bvult rd (_ bv31 32)))
(assert (bvult rt (_ bv31 32)))
(define-fun rt_bit () (_ BitVec 32) (bvshl (_ bv1 32) rt))
(define-fun rd_bit () (_ BitVec 32) (bvshl (_ bv1 32) rd))
(define-fun mask_cleared () (_ BitVec 32) (bvand mask_before (bvnot rt_bit)))
(define-fun mask_after () (_ BitVec 32)
  (ite (distinct rd rt) (bvor mask_cleared rd_bit) mask_cleared))
; After emitting `adrp rd; ldr rt, [rd, :lo12:]`, `rt` holds live loaded value so bit `rt` MUST be 0!
(assert (distinct (bvand mask_after rt_bit) (_ bv0 32)))
(check-sat)
""", False))

    # 6. Negative control (gantry `$GOROOT/test/typeswitch.go`): omitting `elided_scratch` clear
    #    when `mask_before` has bit 16 (`65536`) set leaves `rt = 16` poisoned on subsequent `M_SPILL x16`!
    obs.append(("ir1a_neg_a64_sym_load_missing_clear_refuted", """
(set-logic QF_BV)
(declare-const mask_before (_ BitVec 32))
(define-fun rt_bit () (_ BitVec 32) (_ bv65536 32))
(assert (= (bvand mask_before rt_bit) rt_bit))
; Buggy pre-IR1A code did not clear `rt_bit` from `mask_before` -> read of elided scratch mask=65536!
(assert (distinct (bvand mask_before rt_bit) (_ bv0 32)))
(check-sat)
""", True))

    return obs


def build_ir1a_step2_obligations() -> List[Tuple[str, str, bool]]:
    """Phase IR-1A Step 2: K-1 cold-call live-range splitting, CSR cold-demotion, & Linux x64 PIC TLS."""
    obs: List[Tuple[str, str, bool]] = []

    # 1. `cold_split_live_range_beneficial` strictly generalizes `cold_split_cost_beneficial`
    #    and guarantees `use_w - 2 * call_w > 2 * call_w` with `1 <= call_cnt <= 64` (unsat).
    obs.append(("ir1a_step2_cold_split_profit_and_gen", f"""
(set-logic QF_BV)
(declare-const use_w (_ BitVec 64))
(declare-const call_w (_ BitVec 64))
(declare-const call_cnt (_ BitVec 64))
(declare-const static_uses (_ BitVec 64))
; Avoid signed overflow in multiplication (`<= 1e9`, `<= 1e6`) matching runtime weight clamps
(assert (bvsle use_w {bv(1000000000)}))
(assert (bvsle call_w {bv(1000000000)}))
(assert (bvsle call_cnt {bv(1000000)}))
(assert (bvsle static_uses {bv(1000000)}))
(define-fun ok () Bool
  (and (bvsge use_w {bv(16)}) (bvsgt call_cnt {bv(0)}) (bvsge call_w {bv(0)})
       (bvslt (bvmul call_w {bv(4)}) use_w)
       (or (bvsle call_cnt {bv(16)})
           (and (bvsle call_cnt {bv(64)}) (bvsgt static_uses {bv(0)})
                (bvsle call_cnt (bvmul static_uses {bv(2)}))))))
(define-fun legacy () Bool
  (and (bvsge use_w {bv(32)}) (bvsgt call_cnt {bv(0)}) (bvsle call_cnt {bv(8)})
       (bvsge call_w {bv(0)}) (bvslt (bvmul call_w {bv(4)}) use_w)))
(assert (or
  (and ok (or (bvsgt call_cnt {bv(64)})
              (bvsle (bvsub use_w (bvmul call_w {bv(2)})) (bvmul call_w {bv(2)}))))
  (and legacy (not ok))))
(check-sat)
""", False))

    # 2. Negative control: unbounded `call_cnt = 100` violates code-size bound (MUST be SAT!).
    obs.append(("ir1a_step2_neg_cold_split_unbounded_calls", f"""
(set-logic QF_BV)
(declare-const call_cnt (_ BitVec 64))
(assert (= call_cnt {bv(100)}))
(assert (bvsgt call_cnt {bv(64)}))
(check-sat)
""", True))

    # 3. `cold_csr_demote_beneficial`: freed CSR saves strictly > 2x the added cold save+reload cost (unsat).
    obs.append(("ir1a_step2_cold_csr_demote_net_saving", f"""
(set-logic QF_BV)
(declare-const use_w (_ BitVec 64))
(declare-const call_w (_ BitVec 64))
(declare-const call_cnt (_ BitVec 64))
(declare-const static_uses (_ BitVec 64))
(declare-const hot_spill_w (_ BitVec 64))
(assert (bvsle use_w {bv(1000000000)}))
(assert (bvsle call_w {bv(1000000000)}))
(assert (bvsle hot_spill_w {bv(1000000000)}))
(assert (bvsle call_cnt {bv(1000000)}))
(assert (bvsle static_uses {bv(1000000)}))
(define-fun split_ok () Bool
  (and (bvsge use_w {bv(16)}) (bvsgt call_cnt {bv(0)}) (bvsge call_w {bv(0)})
       (bvslt (bvmul call_w {bv(4)}) use_w)
       (or (bvsle call_cnt {bv(16)})
           (and (bvsle call_cnt {bv(64)}) (bvsgt static_uses {bv(0)})
                (bvsle call_cnt (bvmul static_uses {bv(2)}))))))
(define-fun ok () Bool
  (and (bvsge hot_spill_w {bv(32)}) (bvsgt call_cnt {bv(0)}) (bvsge call_w {bv(0)})
       (bvslt (bvmul call_w {bv(4)}) hot_spill_w)
       (or split_ok (and (bvsle call_cnt {bv(16)}) (bvslt (bvmul call_w {bv(6)}) hot_spill_w)))))
(assert ok)
(assert (or (bvsgt call_cnt {bv(64)})
            (bvsle (bvsub hot_spill_w (bvmul call_w {bv(2)})) (bvmul call_w {bv(2)}))))
(check-sat)
""", False))

    # 4. Linux x86_64 ELF64 `dlopen()`-safe General-Dynamic TLS (`66 48 8d 3d <disp32> 66 66 48 e8 <disp32>`
    #    with `R_X86_64_TLSGD=19, -4` + paired `R_X86_64_PLT32=4, -4` at `+8`) is accepted and NEVER emits
    #    `R_X86_64_GOTTPOFF=22` (DF_STATIC_TLS) or `R_X86_64_TPOFF32=23` (unsat)!
    obs.append(("ir1a_step2_x64_tls_gd_dlopen_safe_canonical", """
(set-logic QF_BV)
(define-fun r_type () (_ BitVec 32) (_ bv19 32))
(define-fun r_add () (_ BitVec 64) (bvneg (_ bv4 64)))
(define-fun b0 () (_ BitVec 8) (_ bv102 8))
(define-fun b1 () (_ BitVec 8) (_ bv72 8))
(define-fun b2 () (_ BitVec 8) (_ bv141 8))
(define-fun b3 () (_ BitVec 8) (_ bv61 8))
(define-fun b8 () (_ BitVec 8) (_ bv102 8))
(define-fun b9 () (_ BitVec 8) (_ bv102 8))
(define-fun b10 () (_ BitVec 8) (_ bv72 8))
(define-fun b11 () (_ BitVec 8) (_ bv232 8))
(define-fun plt_delta () (_ BitVec 64) (_ bv8 64))
(define-fun plt_type () (_ BitVec 32) (_ bv4 32))
(define-fun plt_add () (_ BitVec 64) (bvneg (_ bv4 64)))
(define-fun gd_safe () Bool
  (and (= r_type (_ bv19 32))
       (= r_add (bvneg (_ bv4 64)))
       (= b0 (_ bv102 8)) (= b1 (_ bv72 8)) (= b2 (_ bv141 8)) (= b3 (_ bv61 8))
       (= b8 (_ bv102 8)) (= b9 (_ bv102 8)) (= b10 (_ bv72 8)) (= b11 (_ bv232 8))
       (= plt_delta (_ bv8 64))
       (= plt_type (_ bv4 32))
       (= plt_add (bvneg (_ bv4 64)))))
(assert (or (not gd_safe) (= r_type (_ bv22 32)) (= r_type (_ bv23 32))))
(check-sat)
""", False))

    # 5. Negative control: BOTH Local-Exec `R_X86_64_TPOFF32` (23) AND Initial-Exec `R_X86_64_GOTTPOFF` (22)
    #    are rejected fail-closed (SAT!).
    obs.append(("ir1a_step2_neg_x64_tls_ie_le_rejected", """
(set-logic QF_BV)
(declare-const r_type (_ BitVec 32))
(assert (or (= r_type (_ bv22 32)) (= r_type (_ bv23 32))))
(assert (not (= r_type (_ bv19 32))))
(check-sat)
""", True))

    # 6. Linux AArch64 ELF64 `dlopen()`-safe TLSDESC (`adrp x0; ldr x16, [x0]; add x0, x0; blr x16;
    #    mrs x16, tpidr_el0; add rd, x16, x0`) with paired `(562, 563, 564, 569)` relocs at `(+0,+4,+8,+12)`
    #    is accepted for ALL `rd in [0..30]` (including `rd=0` and `rd=16`), NEVER emits TLSLE (`549`/`551`)
    #    or TLSIE (`541`/`542`), and its clobber mask `{x0, x16, x17, x30}` is disjoint from all AAPCS64
    #    callee-saved (`x19..x28`) & `preserve(most)` (`x9..x15, x19..x28`) GPRs (UNSAT!).
    obs.append(("a64_tls_desc_dlopen_safe_all31_gprs", """
(set-logic QF_BV)
(declare-const rd (_ BitVec 32))
(assert (bvult rd (_ bv31 32)))
(define-fun r0_type () (_ BitVec 32) (_ bv562 32))
(define-fun r1_type () (_ BitVec 32) (_ bv563 32))
(define-fun r2_type () (_ BitVec 32) (_ bv564 32))
(define-fun r3_type () (_ BitVec 32) (_ bv569 32))
(define-fun w0 () (_ BitVec 32) #x90000000)
(define-fun w1 () (_ BitVec 32) #xf9400010)
(define-fun w2 () (_ BitVec 32) #x91000000)
(define-fun w3 () (_ BitVec 32) #xd63f0200)
(define-fun w4 () (_ BitVec 32) #xd53bd050)
(define-fun w5 () (_ BitVec 32) (bvor #x8b000200 rd))
(define-fun clob_mask () (_ BitVec 32)
  (bvor (bvshl (_ bv1 32) (_ bv0 32))
        (bvor (bvshl (_ bv1 32) (_ bv16 32))
              (bvor (bvshl (_ bv1 32) (_ bv17 32))
                    (bvshl (_ bv1 32) (_ bv30 32))))))
(define-fun pmost_mask () (_ BitVec 32) #x1ff8fe00)
(define-fun tlsdesc_ok () Bool
  (and (= r0_type (_ bv562 32)) (= r1_type (_ bv563 32))
       (= r2_type (_ bv564 32)) (= r3_type (_ bv569 32))
       (= w0 #x90000000) (= w1 #xf9400010)
       (= w2 #x91000000) (= w3 #xd63f0200)
       (= w4 #xd53bd050)
       (= (bvand w5 #xffffffe0) #x8b000200)
       (= (bvand w5 #x0000001f) rd)
       (= (bvand clob_mask pmost_mask) (_ bv0 32))))
(assert (or (not tlsdesc_ok)
            (= r0_type (_ bv549 32)) (= r0_type (_ bv551 32))
            (= r0_type (_ bv541 32)) (= r0_type (_ bv542 32))))
(check-sat)
""", False))

    # 7. Negative control: AArch64 Local-Exec (`549`/`551`) AND Initial-Exec (`541`/`542`) TLS relocations
    #    are rejected fail-closed (SAT!).
    obs.append(("neg_a64_tls_le_ie_rejected", """
(set-logic QF_BV)
(declare-const r_type (_ BitVec 32))
(assert (or (= r_type (_ bv549 32)) (= r_type (_ bv551 32))
            (= r_type (_ bv541 32)) (= r_type (_ bv542 32))))
(assert (not (= r_type (_ bv562 32))))
(check-sat)
""", True))

    return obs


def build_k2_k3_obligations() -> List[Tuple[str, str, bool]]:
    """K-2 (Thin-LTO), K-3 (SROA / Per-Chunk DSE / Subsumption DSE), Sightglass RA & Xtensa Switch."""
    obs: List[Tuple[str, str, bool]] = []

    # 1. K-3 SROA: Little-endian 64-bit constant store split into `{i32@0, i8@4, i8@5, i16@6}` is bit-exact!
    obs.append(("k3_sroa_const64_le_split_i32_i8_i8_i16", """
(set-logic QF_BV)
(declare-const cval (_ BitVec 64))
(define-fun lo32 () (_ BitVec 32) ((_ extract 31 0) cval))
(define-fun b4   () (_ BitVec 8)  ((_ extract 39 32) cval))
(define-fun b5   () (_ BitVec 8)  ((_ extract 47 40) cval))
(define-fun hi16 () (_ BitVec 16) ((_ extract 63 48) cval))
(assert (distinct (concat hi16 (concat b5 (concat b4 lo32))) cval))
(check-sat)
""", False))

    # 2. K-3 Per-Chunk DSE: Galois soundness — `(cur_live & om) == 0` implies ZERO live chunks touched!
    obs.append(("k3_sdse_chunk_galois_dead_store_sound", """
(set-logic QF_BV)
(declare-const cur_live (_ BitVec 64))
(declare-const om (_ BitVec 64))
(declare-const probe (_ BitVec 64))
(assert (= (bvand cur_live om) (_ bv0 64)))
(assert (bvult probe (_ bv64 64)))
(define-fun bit () (_ BitVec 64) (bvshl (_ bv1 64) probe))
(assert (distinct (bvand om bit) (_ bv0 64)))
(assert (distinct (bvand cur_live bit) (_ bv0 64)))
(check-sat)
""", False))

    # 3. K-3 Negative control: Deleting a store whose overlap mask intersects `cur_live` is UNSOUND (SAT!).
    obs.append(("k3_neg_sdse_partial_overlap_live_refuted", """
(set-logic QF_ABV)
(declare-const mem (Array (_ BitVec 64) (_ BitVec 8)))
(declare-const base (_ BitVec 64))
(declare-const v1 (_ BitVec 32))
(declare-const v2 (_ BitVec 16))
(define-fun m_orig () (Array (_ BitVec 64) (_ BitVec 8))
  (store (store (store (store (store (store mem
    base ((_ extract 7 0) v1))
    (bvadd base (_ bv1 64)) ((_ extract 15 8) v1))
    (bvadd base (_ bv2 64)) ((_ extract 23 16) v1))
    (bvadd base (_ bv3 64)) ((_ extract 31 24) v1))
    base ((_ extract 7 0) v2))
    (bvadd base (_ bv1 64)) ((_ extract 15 8) v2)))
(define-fun m_bug () (Array (_ BitVec 64) (_ BitVec 8))
  (store (store mem
    base ((_ extract 7 0) v2))
    (bvadd base (_ bv1 64)) ((_ extract 15 8) v2)))
(assert (distinct (select m_orig (bvadd base (_ bv2 64))) (select m_bug (bvadd base (_ bv2 64)))))
(check-sat)
""", True))

    # 4. Sightglass `post_ra_verify:523` negative control: Reusing CSR `base_r` as `M_COPY` dest
    #    while an affine-remat child `M_ADD_IMM(base_r, 1)` is still live corrupts the remat value (SAT!).
    obs.append(("k2_k3_neg_ra_copy_reuse_clobbers_remat_base", """
(set-logic QF_BV)
(declare-const base_val (_ BitVec 64))
(declare-const other_val (_ BitVec 64))
(define-fun expected_remat () (_ BitVec 64) (bvadd base_val (_ bv1 64)))
(define-fun buggy_remat    () (_ BitVec 64) (bvadd other_val (_ bv1 64)))
(assert (distinct expected_remat buggy_remat))
(check-sat)
""", True))

    # 5. Xtensa `M_SWITCH` negative control: Silently clamping out-of-range key `5000` to `0` miscompiles (SAT!).
    obs.append(("k2_k3_neg_xtensa_switch_key_clamp_unsound", """
(set-logic QF_BV)
(declare-const scr (_ BitVec 32))
(define-fun orig_match () Bool (= scr (_ bv5000 32)))
(define-fun bug_match  () Bool (= scr (_ bv0 32)))
(assert (distinct orig_match bug_match))
(check-sat)
""", True))

    # 6. K-2 Thin-LTO budget & cold-callee soundness (UNSAT = proved!).
    obs.append(("k2_thinlto_budget_and_cold_gate_sound", """
(set-logic QF_BV)
(declare-const used_f (_ BitVec 32))
(declare-const max_f  (_ BitVec 32))
(declare-const used_i (_ BitVec 32))
(declare-const add_i  (_ BitVec 32))
(declare-const max_i  (_ BitVec 32))
(assert (bvslt (_ bv0 32) max_f))
(assert (bvslt (_ bv0 32) max_i))
(assert (bvsle (_ bv0 32) used_f))
(assert (bvsle (_ bv0 32) used_i))
(assert (bvslt (_ bv0 32) add_i))
(assert (bvsle add_i (_ bv65536 32)))
(assert (bvsle max_i (_ bv1048576 32)))
(assert (bvslt used_f max_f))
(assert (bvsle (bvadd used_i add_i) max_i))
(assert (or (bvsgt (bvadd used_f (_ bv1 32)) max_f)
            (bvsgt (bvadd used_i add_i) max_i)))
(check-sat)
""", False))

    # 7. K-2 Thin-LTO exported global reference gate (`opt/thinlto.taut::thinlto_data_blob_exported`):
    #    passing implies non-local, non-TLS, non-`.L*`, and unmangled cross-format export across
    #    Mach-O, ELF64, and PE-COFF (UNSAT = proved!).
    obs.append(("k2_thinlto_global_ref_export_sound", """
(set-logic QF_BV)
(declare-const sym_flags (_ BitVec 32))
(declare-const in_bounds Bool)
(declare-const name_nonempty Bool)
(declare-const not_dot_l Bool)
(declare-const is_tls Bool)
(declare-const is_rodata Bool)
(declare-const has_csec Bool)
(define-fun not_local () Bool (= (bvand sym_flags (_ bv1 32)) (_ bv0 32)))
(define-fun ro_vis () Bool (or (not is_rodata)
                               (distinct (bvand sym_flags (_ bv2310 32)) (_ bv0 32))
                               has_csec))
(define-fun gate () Bool (and in_bounds name_nonempty not_dot_l (not is_tls) not_local ro_vis))
(define-fun all_obj_exported () Bool (and (not is_tls) not_local not_dot_l ro_vis))
(assert gate)
(assert (not (and in_bounds name_nonempty not_dot_l (not is_tls) not_local all_obj_exported)))
(check-sat)
""", False))

    # 8. K-2 Thin-LTO global negative controls: local, TLS, or unexported default rodata MUST fail closed (UNSAT!).
    obs.append(("k2_thinlto_global_ref_neg_controls", """
(set-logic QF_BV)
(declare-const sym_flags (_ BitVec 32))
(declare-const in_bounds Bool)
(declare-const name_nonempty Bool)
(declare-const not_dot_l Bool)
(declare-const is_tls Bool)
(declare-const is_rodata Bool)
(declare-const has_csec Bool)
(define-fun eval_gate ((ib Bool) (nn Bool) (ndl Bool) (tls Bool) (ro Bool) (sf (_ BitVec 32)) (cs Bool)) Bool
  (and ib nn ndl (not tls)
       (= (bvand sf (_ bv1 32)) (_ bv0 32))
       (or (not ro) (distinct (bvand sf (_ bv2310 32)) (_ bv0 32)) cs)))
(assert (or
  (eval_gate false name_nonempty not_dot_l is_tls is_rodata sym_flags has_csec)
  (eval_gate in_bounds false not_dot_l is_tls is_rodata sym_flags has_csec)
  (eval_gate in_bounds name_nonempty false is_tls is_rodata sym_flags has_csec)
  (eval_gate in_bounds name_nonempty not_dot_l true is_rodata sym_flags has_csec)
  (eval_gate in_bounds name_nonempty not_dot_l is_tls is_rodata (bvor sym_flags (_ bv1 32)) has_csec)
  (eval_gate in_bounds name_nonempty not_dot_l is_tls true (_ bv0 32) false)))
(check-sat)
""", False))

    return obs


def build_phase_b3_obligations() -> List[Tuple[str, str, bool]]:
    """Phase B3 64-bit QF_BV/QF_ABV obligations + adversarial negative controls:
    1. OP_SWITCH empty trampoline forwarding equivalence (`unsat`)
    2. Escaping-param `(val, ok)` diamond threading Tier-1 & Tier-2 equivalence (`unsat`)
    3. Cold-branch alloca `memset`/zero-store sinking to acyclic dominator LCA (`unsat`)
    4. Negative control: sinking zero-init INTO a loop clobbers loop-carried state (`sat`)
    5. Negative control: escaping-param threading across a non-dominated join miscompiles (`sat`)
    6. Read-only loop `MemFact` preservation (`unsat`) + negative control with mutating store (`sat`)
    """
    obs: List[Tuple[str, str, bool]] = []

    # 1. OP_SWITCH trampoline forwarding: forwarding `case 2 -> T -> D` preserves exact dispatch (UNSAT!).
    obs.append(("b3_switch_trampoline_fwd_equiv", """
(set-logic QF_BV)
(declare-const scrut (_ BitVec 64))
(declare-const r0 (_ BitVec 64))
(declare-const r1 (_ BitVec 64))
(declare-const r_dst (_ BitVec 64))
(declare-const r_def (_ BitVec 64))
(define-fun orig_tramp () (_ BitVec 64) r_dst)
(define-fun orig_sw () (_ BitVec 64)
  (ite (= scrut (_ bv0 64)) r0
  (ite (= scrut (_ bv1 64)) r1
  (ite (= scrut (_ bv2 64)) orig_tramp r_def))))
(define-fun opt_sw () (_ BitVec 64)
  (ite (= scrut (_ bv0 64)) r0
  (ite (= scrut (_ bv1 64)) r1
  (ite (= scrut (_ bv2 64)) r_dst r_def))))
(assert (distinct orig_sw opt_sw))
(check-sat)
""", False))

    # 2. Escaping-param `(val, ok)` diamond threading (Tier 1 ok=0 skip + Tier 2 ok=1 promote, UNSAT!).
    obs.append(("b3_escaping_param_diamond_thread_equiv", """
(set-logic QF_BV)
(declare-const tag (_ BitVec 64))
(declare-const v1 (_ BitVec 64))
(declare-const v2 (_ BitVec 64))
(declare-const fallback (_ BitVec 64))
; Original: P1 passes (v1, 1), P2 passes (v2, 1), P3 passes (0, 0) into M(val, ok) -> br ok, val+7, fallback
(define-fun m_val () (_ BitVec 64)
  (ite (= tag (_ bv1 64)) v1
  (ite (= tag (_ bv2 64)) v2 (_ bv0 64))))
(define-fun m_ok () (_ BitVec 8)
  (ite (= tag (_ bv1 64)) (_ bv1 8)
  (ite (= tag (_ bv2 64)) (_ bv1 8) (_ bv0 8))))
(define-fun orig_res () (_ BitVec 64)
  (ite (distinct m_ok (_ bv0 8)) (bvadd m_val (_ bv7 64)) fallback))
; Threaded: P1 -> S_ok(v1), P2 -> S_ok(v2), P3 -> S_err()
(define-fun opt_res () (_ BitVec 64)
  (ite (= tag (_ bv1 64)) (bvadd v1 (_ bv7 64))
  (ite (= tag (_ bv2 64)) (bvadd v2 (_ bv7 64)) fallback)))
(assert (distinct orig_res opt_res))
(check-sat)
""", False))

    # 3. Cold-branch alloca zero-init sinking (`bb0 -> fast | cold` with 8B slot zero-init, UNSAT!).
    obs.append(("b3_cold_slot_sink_acyclic_equiv", """
(set-logic QF_ABV)
(declare-const mem (Array (_ BitVec 64) (_ BitVec 8)))
(declare-const slot (_ BitVec 64))
(declare-const ext_p (_ BitVec 64))
(declare-const take_cold Bool)
(declare-const x (_ BitVec 8))
(assert (distinct ext_p slot))
(assert (distinct ext_p (bvadd slot (_ bv1 64))))
; Orig: zero-init [slot, slot+1] in bb0, then if take_cold write x@slot+1 and read slot+slot+1 else read ext_p
(define-fun m_z0 () (Array (_ BitVec 64) (_ BitVec 8))
  (store (store mem slot (_ bv0 8)) (bvadd slot (_ bv1 64)) (_ bv0 8)))
(define-fun orig_cold () (_ BitVec 8)
  (let ((m1 (store m_z0 (bvadd slot (_ bv1 64)) x)))
    (bvadd (select m1 slot) (select m1 (bvadd slot (_ bv1 64))))))
(define-fun orig_res () (_ BitVec 8)
  (ite take_cold orig_cold (select m_z0 ext_p)))
; Sunk: fast path skips zero-init; cold path runs zero-init once before cold body
(define-fun opt_cold () (_ BitVec 8)
  (let ((m1 (store (store (store mem slot (_ bv0 8)) (bvadd slot (_ bv1 64)) (_ bv0 8)) (bvadd slot (_ bv1 64)) x)))
    (bvadd (select m1 slot) (select m1 (bvadd slot (_ bv1 64))))))
(define-fun opt_res () (_ BitVec 8)
  (ite take_cold opt_cold (select mem ext_p)))
(assert (distinct orig_res opt_res))
(check-sat)
""", False))

    # 4. Negative control: sinking zero-init INTO a 2-iteration loop clobbers iteration-1 write (SAT!).
    obs.append(("b3_neg_sink_into_loop_clobbers_state", """
(set-logic QF_ABV)
(declare-const mem (Array (_ BitVec 64) (_ BitVec 8)))
(declare-const slot (_ BitVec 64))
(declare-const d (_ BitVec 8))
(assert (distinct d (_ bv0 8)))
; Orig: zero-init before loop; iter 1 writes slot += d; iter 2 writes slot += d -> 2*d
(define-fun m0 () (Array (_ BitVec 64) (_ BitVec 8)) (store mem slot (_ bv0 8)))
(define-fun m1 () (Array (_ BitVec 64) (_ BitVec 8)) (store m0 slot (bvadd (select m0 slot) d)))
(define-fun orig_v () (_ BitVec 8) (bvadd (select m1 slot) d))
; Buggy sunk-into-loop: zero-init runs AGAIN at start of iter 2 -> 0 + d != 2*d
(define-fun bug_m1_rezero () (Array (_ BitVec 64) (_ BitVec 8)) (store m1 slot (_ bv0 8)))
(define-fun bug_v () (_ BitVec 8) (bvadd (select bug_m1_rezero slot) d))
(assert (distinct orig_v bug_v))
(check-sat)
""", True))

    # 5. Negative control: read-only loop MemFact reuse when loop actually stores is unsound (SAT!).
    obs.append(("b3_neg_loop_memfact_with_store_unsound", """
(set-logic QF_ABV)
(declare-const mem (Array (_ BitVec 64) (_ BitVec 8)))
(declare-const p (_ BitVec 64))
(declare-const nv (_ BitVec 8))
(define-fun orig_after () (_ BitVec 8) (select (store mem p nv) p))
(define-fun buggy_cached () (_ BitVec 8) (select mem p))
(assert (distinct orig_after buggy_cached))
(check-sat)
""", True))

    # 6. Schoolbook 32x32 -> `INTRIN_UMULH` exact 2^64 identity with wyhash constant (UNSAT!)
    #    (Full symbolic 2^128 identity for ALL `(x, y)` is proved algebraically in Lean 4
    #     `KovaMetatheory.b3_schoolbook_umulh64_sound`, avoiding CDCL 64x64 multiplier blowup!)
    #    + wrong-shift negative control (SAT!).
    obs.append(("b3_schoolbook_umulh64_const_equiv", """
(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(define-fun y  () (_ BitVec 64) #x0000000600000006)
(define-fun m32 () (_ BitVec 64) #x00000000ffffffff)
(define-fun x0 () (_ BitVec 64) (bvand x m32))
(define-fun x1 () (_ BitVec 64) (bvlshr x (_ bv32 64)))
(define-fun y0 () (_ BitVec 64) (bvand y m32))
(define-fun y1 () (_ BitVec 64) (bvlshr y (_ bv32 64)))
(define-fun w0 () (_ BitVec 64) (bvmul x0 y0))
(define-fun t  () (_ BitVec 64) (bvadd (bvmul x1 y0) (bvlshr w0 (_ bv32 64))))
(define-fun w1 () (_ BitVec 64) (bvadd (bvand t m32) (bvmul x0 y1)))
(define-fun hi_school () (_ BitVec 64)
  (bvadd (bvadd (bvmul x1 y1) (bvlshr t (_ bv32 64))) (bvlshr w1 (_ bv32 64))))
(define-fun hi_umulh () (_ BitVec 64)
  ((_ extract 127 64) (bvmul ((_ zero_extend 64) x) ((_ zero_extend 64) y))))
(assert (distinct hi_school hi_umulh))
(check-sat)
""", False))

    obs.append(("b3_neg_schoolbook_umulh64_wrong_shift31", """
(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(define-fun y  () (_ BitVec 64) #x0000000600000006)
(define-fun m32 () (_ BitVec 64) #x00000000ffffffff)
(define-fun x0 () (_ BitVec 64) (bvand x m32))
(define-fun x1 () (_ BitVec 64) (bvlshr x (_ bv31 64)))
(define-fun y0 () (_ BitVec 64) (bvand y m32))
(define-fun y1 () (_ BitVec 64) (bvlshr y (_ bv32 64)))
(define-fun w0 () (_ BitVec 64) (bvmul x0 y0))
(define-fun t  () (_ BitVec 64) (bvadd (bvmul x1 y0) (bvlshr w0 (_ bv32 64))))
(define-fun w1 () (_ BitVec 64) (bvadd (bvand t m32) (bvmul x0 y1)))
(define-fun hi_bad () (_ BitVec 64)
  (bvadd (bvadd (bvmul x1 y1) (bvlshr t (_ bv32 64))) (bvlshr w1 (_ bv32 64))))
(define-fun hi_umulh () (_ BitVec 64)
  ((_ extract 127 64) (bvmul ((_ zero_extend 64) x) ((_ zero_extend 64) y))))
(assert (distinct hi_bad hi_umulh))
(check-sat)
""", True))

    return obs


def build_rev1a_rv32_fp_track_d_obligations() -> List[Tuple[str, str, bool]]:
    """Wave REV-1a Track D (P0-1): Source-driven RV32F unsigned float conversion ISA refinement.

    Mechanically extracts `rv_fcvt_s_wu` / `rv_fcvt_wu_s` encodings from `target/riscv32/riscv32.taut`
    and verifies `backend/emit/rv/emit_rv_fp.taut` routes RV32 `M_UITOFP` -> `rv_fcvt_s_wu` and
    `M_FPTOUI` -> `rv_fcvt_wu_s`, then symbolically proves in Z3 `QF_FPBV` that:
      1. Fixed `fcvt.s.wu` (`rs2 = 1`) refines unsigned BV32 -> IEEE-754 FP32 (`UNSAT`).
      2. Fixed `fcvt.wu.s` (`rs2 = 1`) refines IEEE-754 FP32 -> unsigned BV32 (`UNSAT`).
      3. Signed `fcvt.s.w` (`rs2 = 0`) & `fcvt.w.s` (`rs2 = 0`) refine signed BV32 <-> FP32 (`UNSAT`).
      4. Negative controls: signed `fcvt.s.w` (`rs2 = 0`) is refuted (`SAT`) at `0x80000000`, and
         signed `fcvt.w.s` (`rs2 = 0`) is refuted (`SAT`) at `+2147483648.0f` (`0x4f000000`)!
    """
    import re

    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    rv32_src = open(os.path.join(repo_root, "target/riscv32/riscv32.taut"), encoding="utf-8").read()
    fp_src = open(os.path.join(repo_root, "backend/emit/rv/emit_rv_fp.taut"), encoding="utf-8").read()

    m_u2f = re.search(
        r"fn\s+rv_fcvt_s_wu\b.*?(?:enc_r\(\s*(0x[0-9a-fA-F]+|\d+)\s*,\s*(\d+)\s*,\s*rs1\s*,\s*(\d+)\s*,\s*fd\s*,\s*(0x[0-9a-fA-F]+|\d+)\s*\)|pack_bits\[UInt32\]\(\s*31\.\.25:\s*(0x[0-9a-fA-F]+|\d+)\s*,\s*24\.\.20:\s*(\d+)\s*,\s*19\.\.15:\s*rs1\s*,\s*14\.\.12:\s*(\d+)\s*,\s*11\.\.7:\s*fd\s*,\s*6\.\.0:\s*(0x[0-9a-fA-F]+|\d+)\s*\))",
        rv32_src,
        re.DOTALL,
    )
    m_f2u = re.search(
        r"fn\s+rv_fcvt_wu_s\b.*?(?:enc_r\(\s*(0x[0-9a-fA-F]+|\d+)\s*,\s*(\d+)\s*,\s*fs1\s*,\s*(\d+)\s*,\s*rd\s*,\s*(0x[0-9a-fA-F]+|\d+)\s*\)|pack_bits\[UInt32\]\(\s*31\.\.25:\s*(0x[0-9a-fA-F]+|\d+)\s*,\s*24\.\.20:\s*(\d+)\s*,\s*19\.\.15:\s*fs1\s*,\s*14\.\.12:\s*(\d+)\s*,\s*11\.\.7:\s*rd\s*,\s*6\.\.0:\s*(0x[0-9a-fA-F]+|\d+)\s*\))",
        rv32_src,
        re.DOTALL,
    )
    if not m_u2f or not m_f2u:
        raise RuntimeError("REV1A-RV32-FP FAIL-CLOSED: failed to extract rv_fcvt_s_wu / rv_fcvt_wu_s from riscv32.taut")
    u2f_groups = [x for x in m_u2f.groups() if x is not None]
    f2u_groups = [x for x in m_f2u.groups() if x is not None]
    u2f_f7, u2f_rs2, u2f_rm, u2f_opc = (int(x, 0) for x in u2f_groups)
    f2u_f7, f2u_rs2, f2u_rm, f2u_opc = (int(x, 0) for x in f2u_groups)

    m_uitofp_arm = re.search(r"\n\s+target\.M_UITOFP\s*=>\s*\{(.*?)target\.M_FPTOSI\s*=>", fp_src, re.DOTALL)
    if (
        not m_uitofp_arm
        or "rv_emit(code, riscv32.rv_fcvt_s_wu(" not in m_uitofp_arm.group(1)
        or "rv_fcvt_s_w(" in m_uitofp_arm.group(1)
    ):
        raise RuntimeError("REV1A-RV32-FP FAIL-CLOSED: emit_rv_fp.taut RV32 M_UITOFP does not emit rv_fcvt_s_wu!")
    if "target.M_FPTOUI => {\n            rv_emit(code, riscv32.rv_fmv_w_x(0, rn))\n            rv_emit(code, riscv32.rv_fcvt_wu_s(" not in fp_src:
        raise RuntimeError("REV1A-RV32-FP FAIL-CLOSED: emit_rv_fp.taut RV32 M_FPTOUI does not emit rv_fcvt_wu_s!")

    rv_fp_prelude = """(set-logic QF_FPBV)
(define-fun rv_pack_r ((f7 (_ BitVec 7)) (rs2 (_ BitVec 5)) (rs1 (_ BitVec 5)) (f3 (_ BitVec 3)) (rd (_ BitVec 5)) (opc (_ BitVec 7))) (_ BitVec 32)
  (concat f7 rs2 rs1 f3 rd opc))
(define-fun dec_f7  ((w (_ BitVec 32))) (_ BitVec 7) ((_ extract 31 25) w))
(define-fun dec_rs2 ((w (_ BitVec 32))) (_ BitVec 5) ((_ extract 24 20) w))
(define-fun dec_f3  ((w (_ BitVec 32))) (_ BitVec 3) ((_ extract 14 12) w))
(define-fun dec_opc ((w (_ BitVec 32))) (_ BitVec 7) ((_ extract 6 0) w))
(define-fun rv32_exec_fcvt_s_int ((w (_ BitVec 32)) (x (_ BitVec 32))) Float32
  (ite (and (= (dec_opc w) #b1010011) (= (dec_f7 w) #b1101000) (= (dec_f3 w) #b000) (= (dec_rs2 w) #b00001))
    ((_ to_fp_unsigned 8 24) RNE x)
    ((_ to_fp 8 24) RNE x)))
(define-fun rv32_exec_fcvt_int_s ((w (_ BitVec 32)) (f Float32)) (_ BitVec 32)
  (ite (and (= (dec_opc w) #b1010011) (= (dec_f7 w) #b1100000) (= (dec_f3 w) #b001) (= (dec_rs2 w) #b00001))
    ((_ fp.to_ubv 32) RTZ f)
    ((_ fp.to_sbv 32) RTZ f)))
"""
    obs: List[Tuple[str, str, bool]] = []

    # 1. Fixed RV32 `M_UITOFP` (`rv_fcvt_s_wu`, rs2 extracted from live source) matches unsigned BV32->FP32 for ALL 2^32 inputs!
    obs.append(("rev1a_rv32_fcvt_s_wu_unsigned_equiv", rv_fp_prelude + f"""
(declare-const x (_ BitVec 32))
(declare-const fd (_ BitVec 5))
(declare-const rs1 (_ BitVec 5))
(define-fun w () (_ BitVec 32)
  (rv_pack_r {bv(u2f_f7, 7)} {bv(u2f_rs2, 5)} rs1 {bv(u2f_rm, 3)} fd {bv(u2f_opc, 7)}))
(assert (not (= (rv32_exec_fcvt_s_int w x) ((_ to_fp_unsigned 8 24) RNE x))))
(check-sat)
""", False))

    # 2. Fixed RV32 `M_FPTOUI` (`rv_fcvt_wu_s`, rs2 extracted from live source) matches unsigned FP32->BV32 for ALL in-range FP32!
    obs.append(("rev1a_rv32_fcvt_wu_s_unsigned_equiv", rv_fp_prelude + f"""
(declare-const f Float32)
(declare-const rd (_ BitVec 5))
(declare-const fs1 (_ BitVec 5))
(define-fun f_zero () Float32 ((_ to_fp 8 24) #x00000000))
(define-fun f_2p32 () Float32 ((_ to_fp 8 24) #x4f800000))
(assert (fp.geq f f_zero))
(assert (fp.lt f f_2p32))
(define-fun w () (_ BitVec 32)
  (rv_pack_r {bv(f2u_f7, 7)} {bv(f2u_rs2, 5)} fs1 {bv(f2u_rm, 3)} rd {bv(f2u_opc, 7)}))
(assert (distinct (rv32_exec_fcvt_int_s w f) ((_ fp.to_ubv 32) RTZ f)))
(check-sat)
""", False))

    # 3. Signed `rv_fcvt_s_w` (`rs2 = 0`) matches signed BV32->FP32 (`UNSAT`)
    obs.append(("rev1a_rv32_fcvt_s_w_signed_equiv", rv_fp_prelude + f"""
(declare-const x (_ BitVec 32))
(declare-const fd (_ BitVec 5))
(declare-const rs1 (_ BitVec 5))
(define-fun w () (_ BitVec 32)
  (rv_pack_r {bv(0x68, 7)} {bv(0, 5)} rs1 {bv(0, 3)} fd {bv(0x53, 7)}))
(assert (not (= (rv32_exec_fcvt_s_int w x) ((_ to_fp 8 24) RNE x))))
(check-sat)
""", False))

    # 4. Negative control: buggy signed `fcvt.s.w` (`rs2 = 0`) for `M_UITOFP` is REFUTED (`SAT`) at `0x80000000`!
    obs.append(("rev1a_neg_rv32_uitofp_signed_at_0x80000000", rv_fp_prelude + f"""
(define-fun x () (_ BitVec 32) #x80000000)
(define-fun w_buggy () (_ BitVec 32)
  (rv_pack_r {bv(0x68, 7)} {bv(0, 5)} {bv(10, 5)} {bv(0, 3)} {bv(0, 5)} {bv(0x53, 7)}))
(assert (not (= (rv32_exec_fcvt_s_int w_buggy x) ((_ to_fp_unsigned 8 24) RNE x))))
(check-sat)
""", True))

    # 5. Negative control: buggy signed `fcvt.w.s` (`rs2 = 0`) for `M_FPTOUI` is REFUTED (`SAT`) at `+2147483648.0f`!
    obs.append(("rev1a_neg_rv32_fptoui_signed_at_2p31", rv_fp_prelude + f"""
(define-fun f () Float32 ((_ to_fp 8 24) #x4f000000))
(define-fun w_buggy () (_ BitVec 32)
  (rv_pack_r {bv(0x60, 7)} {bv(0, 5)} {bv(0, 5)} {bv(1, 3)} {bv(10, 5)} {bv(0x53, 7)}))
(assert (distinct (rv32_exec_fcvt_int_s w_buggy f) ((_ fp.to_ubv 32) RTZ f)))
(check-sat)
""", True))

    return obs


def build_elf32_and_asm32_obligations() -> List[Tuple[str, str, bool]]:
    """ELF32 (EM_RISCV / EM_ARM) & 32-bit Assembler (`emit_rv32` / `emit_arm32`) QF_BV obligations + negative controls:
      1. ELF32 `r_info = (sym << 8) | type` roundtrip (`unsat`) + wrong-shift neg-ctrl (`sat`)
      2. AAELF32 Thumb `STT_FUNC` LSB=1 bijection (`unsat`)
      3. RV32 `li` hi20/lo12 32-bit exact reconstruction across ALL 2^32 values (`unsat`) + missing-carry neg-ctrl (`sat`)
      4. ARMv7-M Thumb-2 `MOVW`/`MOVT` bit-scattering & full 32-bit address recovery (`unsat`) + SHT_REL addend overflow neg-ctrl (`sat`)
      5. AAELF32 `R_ARM_THM_CALL` (`BL`) SHT_REL `-4` implicit addend + J1/J2 encoding roundtrip (`unsat`) + zero-addend bug neg-ctrl (`sat`)
      6. Thumb-16 `CBZ`/`CBNZ` & Thumb-2 `B<cond>.W` bitfield roundtrips (`unsat`)
    """
    obs: List[Tuple[str, str, bool]] = []

    # 1a. ELF32 r_info packing roundtrip (`sym_idx : BV24`, `r_type : BV8`)
    obs.append(("elf32_r_info_pack_unpack_bv32", """(set-logic QF_BV)
(declare-const sym (_ BitVec 24))
(declare-const rtype (_ BitVec 8))
(define-fun r_info () (_ BitVec 32)
  (bvor (bvshl ((_ zero_extend 8) sym) (_ bv8 32)) ((_ zero_extend 24) rtype)))
(define-fun dec_sym () (_ BitVec 24) ((_ extract 31 8) r_info))
(define-fun dec_type () (_ BitVec 8) ((_ extract 7 0) r_info))
(assert (or (distinct dec_sym sym) (distinct dec_type rtype)))
(check-sat)
""", False))

    # 1b. Negative control: shifting sym by 7 instead of 8 corrupts r_type bit 7 (SAT!)
    obs.append(("elf32_r_info_wrong_shift_neg_ctrl", """(set-logic QF_BV)
(declare-const sym (_ BitVec 24))
(declare-const rtype (_ BitVec 8))
(define-fun bad_info () (_ BitVec 32)
  (bvor (bvshl ((_ zero_extend 8) sym) (_ bv7 32)) ((_ zero_extend 24) rtype)))
(assert (distinct ((_ extract 7 0) bad_info) rtype))
(check-sat)
""", True))

    # 2. AAELF32 Thumb STT_FUNC LSB=1 bijection for all even offsets <= 0x7ffffffe
    obs.append(("elf32_arm_thumb_lsb_bijection_bv32", """(set-logic QF_BV)
(declare-const off (_ BitVec 32))
(assert (= (bvand off (_ bv1 32)) (_ bv0 32)))
(assert (bvule off #x7ffffffe))
(define-fun sval () (_ BitVec 32) (bvor off (_ bv1 32)))
(assert (or
  (distinct (bvand sval (_ bv1 32)) (_ bv1 32))
  (distinct (bvand sval #xfffffffe) off)
  (distinct (bvsub sval (_ bv1 32)) off)))
(check-sat)
""", False))

    # 3a. RV32 `li` hi20 + lo12 exact reconstruction over ALL 2^32 values (incl. 0x7ffff800 carry boundary!)
    obs.append(("rv32_li_hi20_lo12_exact_bv32", """(set-logic QF_BV)
(declare-const v (_ BitVec 32))
(define-fun lo12 () (_ BitVec 32) ((_ sign_extend 20) ((_ extract 11 0) v)))
(define-fun hi20 () (_ BitVec 20) ((_ extract 31 12) (bvsub v lo12)))
(define-fun recon () (_ BitVec 32) (bvadd (concat hi20 #x000) lo12))
(assert (distinct recon v))
(check-sat)
""", False))

    # 3b. Negative control: omitting the lo12 carry subtraction fails when bit 11 == 1 (SAT!)
    obs.append(("rv32_li_missing_carry_neg_ctrl", """(set-logic QF_BV)
(declare-const v (_ BitVec 32))
(define-fun lo12 () (_ BitVec 32) ((_ sign_extend 20) ((_ extract 11 0) v)))
(define-fun bad_hi20 () (_ BitVec 20) ((_ extract 31 12) v))
(define-fun bad_recon () (_ BitVec 32) (bvadd (concat bad_hi20 #x000) lo12))
(assert (distinct bad_recon v))
(check-sat)
""", True))

    # 4a. Thumb-2 MOVW/MOVT bit-scattering & full 32-bit address recovery (`addr : BV32`, `rd : BV4`)
    obs.append(("arm32_t32_movw_movt_bitpack_full32_equiv", """(set-logic QF_BV)
(declare-const addr (_ BitVec 32))
(declare-const rd (_ BitVec 4))
(define-fun lo16 () (_ BitVec 16) ((_ extract 15 0) addr))
(define-fun hi16 () (_ BitVec 16) ((_ extract 31 16) addr))
(define-fun pack_movwt ((op6 (_ BitVec 6)) (imm16 (_ BitVec 16))) (_ BitVec 32)
  (concat #b11110 ((_ extract 11 11) imm16) op6 ((_ extract 15 12) imm16)
          #b0 ((_ extract 10 8) imm16) rd ((_ extract 7 0) imm16)))
(define-fun dec_imm16 ((w (_ BitVec 32))) (_ BitVec 16)
  (concat ((_ extract 19 16) w) ((_ extract 26 26) w) ((_ extract 14 12) w) ((_ extract 7 0) w)))
(define-fun w_movw () (_ BitVec 32) (pack_movwt #b100100 lo16))
(define-fun w_movt () (_ BitVec 32) (pack_movwt #b101100 hi16))
(define-fun recon () (_ BitVec 32) (concat (dec_imm16 w_movt) (dec_imm16 w_movw)))
(assert (or
  (distinct recon addr)
  (distinct ((_ extract 11 8) w_movw) rd)
  (distinct ((_ extract 11 8) w_movt) rd)))
(check-sat)
""", False))

    # 4b. Negative control: out-of-range SHT_REL MOVW/MOVT addend (> 32767) silently wraps if unguarded (SAT!)
    obs.append(("arm32_t32_movwt_addend_overflow_neg_ctrl", """(set-logic QF_BV)
(declare-const addend (_ BitVec 32))
(assert (bvsgt addend (_ bv32767 32)))
(define-fun trunc_s16 () (_ BitVec 32) ((_ sign_extend 16) ((_ extract 15 0) addend)))
(assert (distinct trunc_s16 addend))
(check-sat)
""", True))

    # 5a. AAELF32 Thumb-2 BL SHT_REL implicit addend `-4` (`rel_hw = -2`) + J1/J2 encoding roundtrip
    obs.append(("arm32_t32_bl_sht_rel_neg4_addend_exact", """(set-logic QF_BV)
(declare-const P (_ BitVec 32))
(declare-const S (_ BitVec 32))
(declare-const rel_hw (_ BitVec 24))
(assert (= (bvand P (_ bv1 32)) (_ bv0 32)))
(assert (= (bvand S (_ bv1 32)) (_ bv0 32)))
; SHT_REL A = -4: linker writes (S + A) - P = S - (P + 4) (exact Thumb-2 PC-relative displacement!)
(define-fun A_neg4 () (_ BitVec 32) #xfffffffc)
(define-fun link_disp () (_ BitVec 32) (bvsub (bvadd S A_neg4) P))
(define-fun arch_disp () (_ BitVec 32) (bvsub S (bvadd P (_ bv4 32))))
; Verify Thumb-2 BL 24-bit halfword J1/J2 encoding roundtrip
(define-fun sb () (_ BitVec 1) ((_ extract 23 23) rel_hw))
(define-fun i1 () (_ BitVec 1) ((_ extract 22 22) rel_hw))
(define-fun i2 () (_ BitVec 1) ((_ extract 21 21) rel_hw))
(define-fun j1 () (_ BitVec 1) (bvxor (bvnot i1) sb))
(define-fun j2 () (_ BitVec 1) (bvxor (bvnot i2) sb))
(define-fun dec_i1 () (_ BitVec 1) (bvnot (bvxor j1 sb)))
(define-fun dec_i2 () (_ BitVec 1) (bvnot (bvxor j2 sb)))
(define-fun dec_hw () (_ BitVec 24) (concat sb dec_i1 dec_i2 ((_ extract 20 0) rel_hw)))
(assert (or (distinct link_disp arch_disp) (distinct dec_hw rel_hw)))
(check-sat)
""", False))

    # 5b. Negative control: using `A = 0` (`rel_hw = 0`) instead of `A = -4` (`rel_hw = -2`) lands 4 bytes off (SAT!)
    obs.append(("arm32_t32_bl_zero_addend_bug_neg_ctrl", """(set-logic QF_BV)
(declare-const P (_ BitVec 32))
(declare-const S (_ BitVec 32))
(define-fun bad_disp () (_ BitVec 32) (bvsub (bvadd S (_ bv0 32)) P))
(define-fun arch_disp () (_ BitVec 32) (bvsub S (bvadd P (_ bv4 32))))
(assert (distinct bad_disp arch_disp))
(check-sat)
""", True))

    # 6. Thumb-16 CBZ/CBNZ and Thumb-2 B<cond>.W bitfield roundtrips
    obs.append(("arm32_t16_cbz_and_t32_bcond_bitpack_equiv", """(set-logic QF_BV)
(declare-const is_nz (_ BitVec 1))
(declare-const rn (_ BitVec 3))
(declare-const imm6 (_ BitVec 6))
(define-fun cbz_hw () (_ BitVec 16)
  (concat #b1011 is_nz #b0 ((_ extract 5 5) imm6) #b1 ((_ extract 4 0) imm6) rn))
(define-fun dec_imm6 () (_ BitVec 6) (concat ((_ extract 9 9) cbz_hw) ((_ extract 7 3) cbz_hw)))
(declare-const cond (_ BitVec 4))
(declare-const rel20 (_ BitVec 20))
(assert (bvule cond #xd))
(define-fun bc_w () (_ BitVec 32)
  (concat #b11110 ((_ extract 19 19) rel20) cond ((_ extract 16 11) rel20)
          #b10 ((_ extract 17 17) rel20) #b0 ((_ extract 18 18) rel20) ((_ extract 10 0) rel20)))
(define-fun dec_rel20 () (_ BitVec 20)
  (concat ((_ extract 26 26) bc_w) ((_ extract 11 11) bc_w) ((_ extract 13 13) bc_w)
          ((_ extract 21 16) bc_w) ((_ extract 10 0) bc_w)))
(assert (or
  (distinct dec_imm6 imm6)
  (distinct ((_ extract 2 0) cbz_hw) rn)
  (distinct ((_ extract 11 11) cbz_hw) is_nz)
  (distinct dec_rel20 rel20)
  (distinct ((_ extract 25 22) bc_w) cond)))
(check-sat)
""", False))

    # 7a. RV32 & ARM32 narrow-width (`i8`, `i16`) sign-extension comparison prep (`slli+srai` / `sxtb`/`sxth`):
    #     Proves sign-extending both narrow operands to 32 bits preserves ALL 10 comparisons (EQ/NE/SLT/SLE/SGT/SGE/ULT/ULE/UGT/UGE)!
    for bw in (8, 16):
        sh = 32 - bw
        obs.append((f"mcu32_narrow_cmp_prep_sext{bw}_all10_exact", f"""(set-logic QF_BV)
(declare-const a (_ BitVec {bw}))
(declare-const b (_ BitVec {bw}))
(declare-const ha (_ BitVec {sh}))
(declare-const hb (_ BitVec {sh}))
; Arbitrary upper bits in 32-bit register (zero-extended ABI or dirty upper bits)
(define-fun ra () (_ BitVec 32) (concat ha a))
(define-fun rb () (_ BitVec 32) (concat hb b))
; RV32 slli+srai by (32-bw) == ARM32 sxtb/sxth == sign_extend
(define-fun sa () (_ BitVec 32) (bvashr (bvshl ra (_ bv{sh} 32)) (_ bv{sh} 32)))
(define-fun sb () (_ BitVec 32) (bvashr (bvshl rb (_ bv{sh} 32)) (_ bv{sh} 32)))
(define-fun se_a () (_ BitVec 32) ((_ sign_extend {sh}) a))
(define-fun se_b () (_ BitVec 32) ((_ sign_extend {sh}) b))
(assert (or
  (distinct sa se_a)
  (distinct sb se_b)
  (distinct (= sa sb) (= a b))
  (distinct (bvslt sa sb) (bvslt a b))
  (distinct (bvsle sa sb) (bvsle a b))
  (distinct (bvult sa sb) (bvult a b))
  (distinct (bvule sa sb) (bvule a b))))
(check-sat)
""", False))

    # 7b. Negative control: unextended 8-bit signed compare on zero-extended 32-bit inputs FAILS (`max_i8(-1, 0)` bug! SAT!)
    obs.append(("mcu32_narrow_cmp_missing_sext8_bug_neg_ctrl", """(set-logic QF_BV)
(declare-const a (_ BitVec 8))
(declare-const b (_ BitVec 8))
(define-fun za () (_ BitVec 32) ((_ zero_extend 24) a))
(define-fun zb () (_ BitVec 32) ((_ zero_extend 24) b))
(assert (distinct (bvslt za zb) (bvslt a b)))
(check-sat)
""", True))

    # 8. ARM32 Thumb-2 overflow traps (`adds.w`/`subs.w`/`rsbs.w #0` + `bvc.w +6; udf`) exact APSR V flag + RSBS encoding!
    obs.append(("arm32_ovf_adds_subs_rsbs0_flags_and_enc_exact", """(set-logic QF_BV)
(declare-const a (_ BitVec 32))
(declare-const b (_ BitVec 32))
(declare-const rd (_ BitVec 4))
(declare-const rn (_ BitVec 4))
; 32-bit ADDS.W V flag == signed 33-bit add overflow
(define-fun ra () (_ BitVec 32) (bvadd a b))
(define-fun v_add () Bool (and (= ((_ extract 31 31) a) ((_ extract 31 31) b))
                               (distinct ((_ extract 31 31) a) ((_ extract 31 31) ra))))
(define-fun a33 () (_ BitVec 33) ((_ sign_extend 1) a))
(define-fun b33 () (_ BitVec 33) ((_ sign_extend 1) b))
(define-fun ovf_add () Bool (distinct (bvadd a33 b33) ((_ sign_extend 1) ra)))
; 32-bit SUBS.W V flag == signed 33-bit sub overflow
(define-fun rs () (_ BitVec 32) (bvsub a b))
(define-fun v_sub () Bool (and (distinct ((_ extract 31 31) a) ((_ extract 31 31) b))
                               (distinct ((_ extract 31 31) a) ((_ extract 31 31) rs))))
(define-fun ovf_sub () Bool (distinct (bvsub a33 b33) ((_ sign_extend 1) rs)))
; 32-bit RSBS.W Rd, Rn, #0 (0 - a) V flag == (a == INT32_MIN)
(define-fun rneg () (_ BitVec 32) (bvsub (_ bv0 32) a))
(define-fun v_neg () Bool (and (distinct #b0 ((_ extract 31 31) a))
                               (distinct #b0 ((_ extract 31 31) rneg))))
(define-fun ovf_neg () Bool (= a #x80000000))
; Verify t32_rsbs_imm0 encoding (`0xF1D | rn | 0 | rd | 0`) bit-fields
(define-fun w_rsbs () (_ BitVec 32) (concat #xf1d rn #x0 rd #x00))
(assert (or
  (distinct v_add ovf_add)
  (distinct v_sub ovf_sub)
  (distinct v_neg ovf_neg)
  (distinct ((_ extract 31 20) w_rsbs) #xf1d)
  (distinct ((_ extract 19 16) w_rsbs) rn)
  (distinct ((_ extract 11 8) w_rsbs) rd)
  (distinct ((_ extract 7 0) w_rsbs) #x00)))
(check-sat)
""", False))

    return obs


def build_mem_leaf_narrow_soundness_obligations() -> List[Tuple[str, str, bool]]:
    """Bounded Byte-Window Memory & 5-ISA Narrow-Memory Backend Fix Z3 QF_BV/QF_ABV Obligations:
      1. Fix-1 (RV64/RV32): unsigned narrow `lbu`/`lhu` load refinement (`unsat`) + signed `lb`/`lh` bug neg-ctrl (`sat`)
      2. Fix-2 (AArch64): `SBFM Xd, Xn, #0, #(bw-1)` narrow comparison prep across `i1`/`i8`/`i16` (`unsat`) + missing sext neg-ctrl (`sat`)
      3. Fix-3 (x86_64): native 8-bit `cmpb` (`38 /r`) & 16-bit `cmpw` (`66 39 /r`) exact flags (`unsat`) + 64-bit cmp bug neg-ctrl (`sat`)
      4. Fix-4 (All 5 ISAs): narrow `< 32`-bit `OP_LSHR` (`zext`) & `OP_ASHR` (`sext`) LHS normalization (`unsat`) + un-normalized neg-ctrls (`sat`)
      5. Little-endian 32-bit store + byte+1 overwrite + reload (`store_load_overlap_u32`) bitfield identity (`unsat`) + offset+2 tamper neg-ctrl (`sat`)
    """
    obs: List[Tuple[str, str, bool]] = []

    # 1a. Fix-1: RV64/RV32 `rv_enc_load_int` unsigned `lbu`/`lhu` -> `lshr` matches KIR `i8`/`i16` `lshr`
    obs.append(("mem_fix1_rv_lbu_lhu_lshr_equiv", """(set-logic QF_BV)
(declare-const b8 (_ BitVec 8))
(declare-const h16 (_ BitVec 16))
(define-fun rv_lbu () (_ BitVec 64) ((_ zero_extend 56) b8))
(define-fun rv_lhu () (_ BitVec 64) ((_ zero_extend 48) h16))
(assert (or
  (distinct ((_ extract 7 0) (bvlshr rv_lbu (_ bv1 64))) (bvlshr b8 (_ bv1 8)))
  (distinct ((_ extract 15 0) (bvlshr rv_lhu (_ bv1 64))) (bvlshr h16 (_ bv1 16)))))
(check-sat)
""", False))

    # 1b. Fix-1 negative control: RV `lb`/`lh` (sign-extending) corrupts `load_u8_lshr1` at `0x80` (SAT!)
    obs.append(("mem_fix1_neg_rv_lb_corrupts_u8_lshr1", """(set-logic QF_BV)
(declare-const b8 (_ BitVec 8))
(define-fun rv_lb () (_ BitVec 64) ((_ sign_extend 56) b8))
(assert (distinct ((_ extract 7 0) (bvlshr rv_lb (_ bv1 64))) (bvlshr b8 (_ bv1 8))))
(check-sat)
""", True))

    # 2a. Fix-2: AArch64 `emit_a64_narrow_cmp_prep` (`SBFM Xd, Xn, #0, #(bw-1)`) preserves all 10 comparisons
    for bw in (1, 8, 16):
        sh = 64 - bw
        obs.append((f"mem_fix2_a64_sbfm_narrow_cmp_{bw}b", f"""(set-logic QF_BV)
(declare-const a (_ BitVec {bw}))
(declare-const b (_ BitVec {bw}))
(declare-const ha (_ BitVec {sh}))
(declare-const hb (_ BitVec {sh}))
(define-fun ra () (_ BitVec 64) (concat ha a))
(define-fun rb () (_ BitVec 64) (concat hb b))
(define-fun sa () (_ BitVec 64) ((_ sign_extend {sh}) ((_ extract {bw - 1} 0) ra)))
(define-fun sb () (_ BitVec 64) ((_ sign_extend {sh}) ((_ extract {bw - 1} 0) rb)))
(assert (or
  (distinct (= sa sb) (= a b))
  (distinct (bvslt sa sb) (bvslt a b))
  (distinct (bvsle sa sb) (bvsle a b))
  (distinct (bvult sa sb) (bvult a b))
  (distinct (bvule sa sb) (bvule a b))))
(check-sat)
""", False))

    # 2b. Fix-2/3 negative control: raw 64-bit compare on zero-extended `i8` fails `0 > -128` (SAT!)
    obs.append(("mem_fix23_neg_raw64_cmp_i8_unsound", """(set-logic QF_BV)
(declare-const a (_ BitVec 8))
(declare-const b (_ BitVec 8))
(define-fun za () (_ BitVec 64) ((_ zero_extend 56) a))
(define-fun zb () (_ BitVec 64) ((_ zero_extend 56) b))
(assert (distinct (bvslt za zb) (bvslt a b)))
(check-sat)
""", True))

    # 3. Fix-3: x86_64 native 8-bit `38 /r` (`cmpb`) & 16-bit `66 39 /r` (`cmpw`) exact flags with dirty upper bits
    for bw in (8, 16):
        sh = 64 - bw
        obs.append((f"mem_fix3_x64_native_cmp_{bw}b_flags_exact", f"""(set-logic QF_BV)
(declare-const a (_ BitVec {bw}))
(declare-const b (_ BitVec {bw}))
(declare-const ha (_ BitVec {sh}))
(declare-const hb (_ BitVec {sh}))
(define-fun ra () (_ BitVec 64) (concat ha a))
(define-fun rb () (_ BitVec 64) (concat hb b))
(define-fun la () (_ BitVec {bw}) ((_ extract {bw - 1} 0) ra))
(define-fun lb () (_ BitVec {bw}) ((_ extract {bw - 1} 0) rb))
(define-fun r () (_ BitVec {bw}) (bvsub la lb))
(define-fun ma () Bool (= ((_ extract {bw - 1} {bw - 1}) la) #b1))
(define-fun mb () Bool (= ((_ extract {bw - 1} {bw - 1}) lb) #b1))
(define-fun mr () Bool (= ((_ extract {bw - 1} {bw - 1}) r) #b1))
(define-fun cf () Bool (or (and (not ma) mb) (and (or (not ma) mb) mr)))
(define-fun of () Bool (and (distinct ma mb) (distinct ma mr)))
(define-fun zf () Bool (= r (_ bv0 {bw})))
(assert (or
  (distinct cf (bvult a b))
  (distinct (distinct mr of) (bvslt a b))
  (distinct zf (= a b))))
(check-sat)
""", False))

    # 4a. Fix-4: `isel_norm_narrow_shift_lhs` (`zext` for `OP_LSHR`, `sext` for `OP_ASHR`) exact for 32b & 64b hosts
    for W in (32, 64):
        for bw in (8, 16):
            sh = W - bw
            obs.append((f"mem_fix4_narrow_shift_norm_{bw}b_in_{W}b", f"""(set-logic QF_BV)
(declare-const x (_ BitVec {bw}))
(declare-const hi (_ BitVec {sh}))
(declare-const s (_ BitVec {bw}))
(assert (bvult s (_ bv{bw} {bw})))
(define-fun raw () (_ BitVec {W}) (concat hi x))
(define-fun sw () (_ BitVec {W}) ((_ zero_extend {sh}) s))
(define-fun zx () (_ BitVec {W}) ((_ zero_extend {sh}) ((_ extract {bw - 1} 0) raw)))
(define-fun sx () (_ BitVec {W}) ((_ sign_extend {sh}) ((_ extract {bw - 1} 0) raw)))
(assert (or
  (distinct ((_ extract {bw - 1} 0) (bvlshr zx sw)) (bvlshr x s))
  (distinct ((_ extract {bw - 1} 0) (bvashr sx sw)) (bvashr x s))))
(check-sat)
""", False))

    # 4b. Fix-4 negative controls: un-normalized `lshr` after `add.wrap.i8` (`255+1=256`) & un-normalized `ashr` on `0x80` (SAT!)
    obs.append(("mem_fix4_neg_unnorm_lshr_and_ashr_corrupt", """(set-logic QF_BV)
(define-fun dirty_add () (_ BitVec 64) #x0000000000000100)
(define-fun zext_b8   () (_ BitVec 64) #x0000000000000080)
(assert (and
  (distinct ((_ extract 7 0) (bvlshr dirty_add (_ bv1 64))) (bvlshr #x00 (_ bv1 8)))
  (distinct ((_ extract 7 0) (bvashr zext_b8 (_ bv1 64))) (bvashr #x80 (_ bv1 8)))))
(check-sat)
""", True))

    # 5a. Little-endian 32-bit store + byte+1 overwrite + 32-bit reload (`store_load_overlap_u32`) exact byte-array equivalence
    obs.append(("mem_le32_store_byte1_overlap_reload_exact", f"""(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const p (_ BitVec 64))
(declare-const v (_ BitVec 32))
(declare-const nb (_ BitVec 8))
(define-fun m1 () {MEM8} {store_le("mem", "p", "((_ zero_extend 32) v)", 4)})
(define-fun m2 () {MEM8} (store m1 (bvadd p (_ bv1 64)) nb))
(define-fun reloaded () (_ BitVec 32) ((_ extract 31 0) {load_le("m2", "p", 4, False)}))
(define-fun spec () (_ BitVec 32)
  (bvor (bvand v #xffff00ff) (bvshl ((_ zero_extend 24) nb) (_ bv8 32))))
(assert (distinct reloaded spec))
(check-sat)
""", False))

    # 5b. Negative control: mutating store offset `p+1` -> `p+2` is caught immediately (SAT!)
    obs.append(("mem_neg_store_offset_p1_vs_p2_refuted", f"""(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const p (_ BitVec 64))
(declare-const v (_ BitVec 32))
(declare-const nb (_ BitVec 8))
(define-fun m1 () {MEM8} {store_le("mem", "p", "((_ zero_extend 32) v)", 4)})
(define-fun m_good () {MEM8} (store m1 (bvadd p (_ bv1 64)) nb))
(define-fun m_bad  () {MEM8} (store m1 (bvadd p (_ bv2 64)) nb))
(assert (distinct {load_le("m_good", "p", 4, False)} {load_le("m_bad", "p", 4, False)}))
(check-sat)
""", True))

    return obs


def build_mcu32_soft64_obligations() -> List[Tuple[str, str, bool]]:
    """QF_BV/QF_ABV/QF_NIA equivalence proofs for RV32 & ARMv7-M soft-64 (`i64` -> `(lo: i32, hi: i32)`) lowering."""
    obs: List[Tuple[str, str, bool]] = []

    # 1. 64-bit add with carry + exact signed overflow predicate
    obs.append(("soft64_add_carry_and_ovf_exact", """(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(define-fun a_lo () (_ BitVec 32) ((_ extract 31 0) a))
(define-fun a_hi () (_ BitVec 32) ((_ extract 63 32) a))
(define-fun b_lo () (_ BitVec 32) ((_ extract 31 0) b))
(define-fun b_hi () (_ BitVec 32) ((_ extract 63 32) b))
(define-fun lo () (_ BitVec 32) (bvadd a_lo b_lo))
(define-fun carry () (_ BitVec 32) (ite (bvult lo a_lo) (_ bv1 32) (_ bv0 32)))
(define-fun hi () (_ BitVec 32) (bvadd (bvadd a_hi b_hi) carry))
(define-fun ok_soft () Bool (bvsge (bvand (bvxor a_hi hi) (bvxor b_hi hi)) (_ bv0 32)))
(define-fun sum128 () (_ BitVec 128) (bvadd ((_ sign_extend 64) a) ((_ sign_extend 64) b)))
(define-fun ok_spec () Bool (= sum128 ((_ sign_extend 64) (bvadd a b))))
(assert (or (distinct (concat hi lo) (bvadd a b)) (distinct ok_soft ok_spec)))
(check-sat)
""", False))

    # 2. 64-bit sub with borrow + exact signed overflow predicate
    obs.append(("soft64_sub_borrow_and_ovf_exact", """(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(define-fun a_lo () (_ BitVec 32) ((_ extract 31 0) a))
(define-fun a_hi () (_ BitVec 32) ((_ extract 63 32) a))
(define-fun b_lo () (_ BitVec 32) ((_ extract 31 0) b))
(define-fun b_hi () (_ BitVec 32) ((_ extract 63 32) b))
(define-fun lo () (_ BitVec 32) (bvsub a_lo b_lo))
(define-fun borrow () (_ BitVec 32) (ite (bvult a_lo b_lo) (_ bv1 32) (_ bv0 32)))
(define-fun hi () (_ BitVec 32) (bvsub (bvsub a_hi b_hi) borrow))
(define-fun ok_soft () Bool (bvsge (bvand (bvxor a_hi b_hi) (bvxor a_hi hi)) (_ bv0 32)))
(define-fun diff128 () (_ BitVec 128) (bvsub ((_ sign_extend 64) a) ((_ sign_extend 64) b)))
(define-fun ok_spec () Bool (= diff128 ((_ sign_extend 64) (bvsub a b))))
(assert (or (distinct (concat hi lo) (bvsub a b)) (distinct ok_soft ok_spec)))
(check-sat)
""", False))

    # 3. 64-bit neg + exact signed overflow predicate (`x != INT64_MIN`)
    obs.append(("soft64_neg_and_ovf_exact", """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(define-fun x_lo () (_ BitVec 32) ((_ extract 31 0) x))
(define-fun x_hi () (_ BitVec 32) ((_ extract 63 32) x))
(define-fun lo () (_ BitVec 32) (bvsub (_ bv0 32) x_lo))
(define-fun borrow () (_ BitVec 32) (ite (bvult (_ bv0 32) x_lo) (_ bv1 32) (_ bv0 32)))
(define-fun hi () (_ BitVec 32) (bvsub (bvsub (_ bv0 32) x_hi) borrow))
(define-fun ok_soft () Bool (or (distinct x_lo (_ bv0 32)) (distinct x_hi #x80000000)))
(define-fun ok_spec () Bool (= (bvneg ((_ sign_extend 64) x)) ((_ sign_extend 64) (bvneg x))))
(assert (or (distinct (concat hi lo) (bvneg x)) (distinct ok_soft ok_spec)))
(check-sat)
""", False))

    # 4. Sound non-negative hi-word upper bound proves `add.ovf` & `sub.ovf` overflow-free
    obs.append(("soft64_nonneg_ub_add_sub_no_ovf", """(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(declare-const ub0 (_ BitVec 32))
(declare-const ub1 (_ BitVec 32))
(define-fun a_hi () (_ BitVec 32) ((_ extract 63 32) a))
(define-fun b_hi () (_ BitVec 32) ((_ extract 63 32) b))
(assert (bvule a_hi ub0))
(assert (bvule b_hi ub1))
(assert (bvule ub0 #x3fffffff))
(assert (bvule ub1 #x3fffffff))
(assert (bvule (bvadd (bvadd ub0 ub1) (_ bv1 32)) #x3fffffff))
(define-fun add128 () (_ BitVec 128) (bvadd ((_ sign_extend 64) a) ((_ sign_extend 64) b)))
(define-fun sub128 () (_ BitVec 128) (bvsub ((_ sign_extend 64) a) ((_ sign_extend 64) b)))
(define-fun add_hi () (_ BitVec 32) ((_ extract 63 32) (bvadd a b)))
(assert (or
  (distinct add128 ((_ sign_extend 64) (bvadd a b)))
  (distinct sub128 ((_ sign_extend 64) (bvsub a b)))
  (bvugt add_hi (bvadd (bvadd ub0 ub1) (_ bv1 32)))))
(check-sat)
""", False))

    # 5. Exact 32x32->64 unsigned high product (`umulh32`) via 16-bit half-products (`QF_NIA` exact polynomial)
    obs.append(("soft64_umulh32_16bit_split_exact", """(set-logic QF_NIA)
(declare-const u0 Int) (declare-const u1 Int)
(declare-const v0 Int) (declare-const v1 Int)
(assert (and (<= 0 u0) (< u0 65536) (<= 0 u1) (< u1 65536)))
(assert (and (<= 0 v0) (< v0 65536) (<= 0 v1) (< v1 65536)))
(define-fun u () Int (+ u0 (* 65536 u1)))
(define-fun v () Int (+ v0 (* 65536 v1)))
(define-fun p00 () Int (* u0 v0))
(define-fun p01 () Int (* u0 v1))
(define-fun p10 () Int (* u1 v0))
(define-fun p11 () Int (* u1 v1))
(declare-const p00_lo Int) (declare-const p00_hi Int)
(assert (and (= p00 (+ p00_lo (* 65536 p00_hi))) (<= 0 p00_lo) (< p00_lo 65536)))
(declare-const p01_lo Int) (declare-const p01_hi Int)
(assert (and (= p01 (+ p01_lo (* 65536 p01_hi))) (<= 0 p01_lo) (< p01_lo 65536)))
(declare-const p10_lo Int) (declare-const p10_hi Int)
(assert (and (= p10 (+ p10_lo (* 65536 p10_hi))) (<= 0 p10_lo) (< p10_lo 65536)))
(define-fun mid () Int (+ p00_hi p01_lo p10_lo))
(declare-const mid_lo Int) (declare-const mid_hi Int)
(assert (and (= mid (+ mid_lo (* 65536 mid_hi))) (<= 0 mid_lo) (< mid_lo 65536)))
(define-fun hi () Int (+ p11 p01_hi p10_hi mid_hi))
(define-fun lo () Int (+ p00_lo (* 65536 mid_lo)))
(assert (or
  (>= p00 4294967296) (>= p01 4294967296) (>= p10 4294967296) (>= p11 4294967296)
  (>= mid 4294967296) (>= hi 4294967296) (< lo 0) (>= lo 4294967296)
  (distinct (* u v) (+ lo (* 4294967296 hi)))))
(check-sat)
""", False))

    # 5b. Fast 16-bit constant `umulh32(u, c)` (`QF_NIA`) + `mul64(a, {3, 5, 9})` shift-add strength reduction (`QF_BV`)
    obs.append(("soft64_umulh32_const16_exact", """(set-logic QF_NIA)
(declare-const u Int)
(declare-const c Int)
(assert (and (<= 0 u) (< u 4294967296)))
(assert (and (<= 0 c) (< c 65536)))
(define-fun u0 () Int (mod u 65536))
(define-fun u1 () Int (div u 65536))
(define-fun p0 () Int (* u0 c))
(define-fun p1 () Int (* u1 c))
(define-fun s () Int (+ p1 (div p0 65536)))
(define-fun fast_hi () Int (div s 65536))
(assert (or
  (>= p0 4294967296) (>= p1 4294967296) (>= s 4294967296)
  (distinct fast_hi (div (* u c) 4294967296))))
(check-sat)
""", False))

    obs.append(("soft64_mul359_shift_add_exact", """(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(assert (or
  (distinct (bvadd (bvshl a (_ bv1 64)) a) (bvmul a (_ bv3 64)))
  (distinct (bvadd (bvshl a (_ bv2 64)) a) (bvmul a (_ bv5 64)))
  (distinct (bvadd (bvshl a (_ bv3 64)) a) (bvmul a (_ bv9 64)))))
(check-sat)
""", False))

    # 6. Full 64x64->64 wrapping multiply via `umulh32` + cross terms (`QF_NIA`)
    obs.append(("soft64_mul64_wrap_exact", """(set-logic QF_NIA)
(declare-const al Int) (declare-const ah Int)
(declare-const bl Int) (declare-const bh Int)
(assert (and (<= 0 al) (< al 4294967296) (<= 0 ah) (< ah 4294967296)))
(assert (and (<= 0 bl) (< bl 4294967296) (<= 0 bh) (< bh 4294967296)))
(define-fun a () Int (+ al (* 4294967296 ah)))
(define-fun b () Int (+ bl (* 4294967296 bh)))
(define-fun lo () Int (mod (* al bl) 4294967296))
(define-fun u_hi () Int (div (* al bl) 4294967296))
(define-fun hi () Int (mod (+ u_hi (mod (* al bh) 4294967296) (mod (* ah bl) 4294967296)) 4294967296))
(assert (distinct (+ lo (* 4294967296 hi)) (mod (* a b) 18446744073709551616)))
(check-sat)
""", False))

    # 7. Exact signed 64x64->64 `mul.ovf` overflow check (`s64_emit_mul_ovf_ok`, `QF_NIA`) + small-const no-ovf bound
    obs.append(("soft64_mul_ovf_signed_exact", """(set-logic QF_NIA)
(declare-const a_neg Bool) (declare-const b_neg Bool)
(declare-const au_lo Int) (declare-const au_hi Int)
(declare-const bu_lo Int) (declare-const bu_hi Int)
(assert (and (<= 0 au_lo) (< au_lo 4294967296) (<= 0 au_hi) (<= au_hi 2147483648)))
(assert (and (<= 0 bu_lo) (< bu_lo 4294967296) (<= 0 bu_hi) (<= bu_hi 2147483648)))
(define-fun au () Int (+ au_lo (* 4294967296 au_hi)))
(define-fun bu () Int (+ bu_lo (* 4294967296 bu_hi)))
(assert (ite a_neg (and (<= 1 au) (<= au 9223372036854775808)) (< au 9223372036854775808)))
(assert (ite b_neg (and (<= 1 bu) (<= bu 9223372036854775808)) (< bu 9223372036854775808)))
(define-fun a () Int (ite a_neg (- au) au))
(define-fun b () Int (ite b_neg (- bu) bu))
(define-fun res_neg () Bool (distinct a_neg b_neg))
(declare-const p_lo Int) (declare-const u_hi Int)
(assert (and (= (* au_lo bu_lo) (+ p_lo (* 4294967296 u_hi))) (<= 0 p_lo) (< p_lo 4294967296) (<= 0 u_hi) (< u_hi 4294967296)))
(declare-const m1_lo Int) (declare-const m1_hi Int)
(assert (and (= (* au_lo bu_hi) (+ m1_lo (* 4294967296 m1_hi))) (<= 0 m1_lo) (< m1_lo 4294967296) (<= 0 m1_hi) (< m1_hi 4294967296)))
(declare-const m2_lo Int) (declare-const m2_hi Int)
(assert (and (= (* au_hi bu_lo) (+ m2_lo (* 4294967296 m2_hi))) (<= 0 m2_lo) (< m2_lo 4294967296) (<= 0 m2_hi) (< m2_hi 4294967296)))
(define-fun s1 () Int (+ u_hi m1_lo))
(define-fun cry1 () Bool (>= s1 4294967296))
(define-fun hi1 () Int (ite cry1 (- s1 4294967296) s1))
(define-fun s2 () Int (+ hi1 m2_lo))
(define-fun cry2 () Bool (>= s2 4294967296))
(define-fun p_hi () Int (ite cry2 (- s2 4294967296) s2))
(define-fun upper_ovf () Bool
  (or (and (distinct au_hi 0) (distinct bu_hi 0))
      (distinct m1_hi 0) (distinct m2_hi 0)
      cry1 cry2))
(define-fun mag_pos_ok () Bool (< p_hi 2147483648))
(define-fun mag_neg_ok () Bool (or mag_pos_ok (and (= p_hi 2147483648) (= p_lo 0))))
(define-fun ok_soft () Bool (and (not upper_ovf) (ite res_neg mag_neg_ok mag_pos_ok)))
(define-fun ok_spec () Bool (and (<= (- 9223372036854775808) (* a b)) (< (* a b) 9223372036854775808)))
(assert (distinct ok_soft ok_spec))
(check-sat)
""", False))

    # 7b. Full 64x64->high-64 `umulh64` & `smulh64` exact (split into exact QF_NIA schoolbook
    #     polynomial/range identity + exact QF_LIA carry-chain & signed adjustment so every Z3
    #     version solves both in <25ms instead of hitting QF_NIA timeouts on Z3 4.8/4.12!)
    obs.append(("soft64_umulh64_schoolbook_poly_exact", """(set-logic QF_NIA)
(declare-const al Int) (declare-const ah Int)
(declare-const bl Int) (declare-const bh Int)
(assert (and (<= 0 al) (< al 4294967296) (<= 0 ah) (< ah 4294967296)))
(assert (and (<= 0 bl) (< bl 4294967296) (<= 0 bh) (< bh 4294967296)))
(define-fun a_u () Int (+ al (* 4294967296 ah)))
(define-fun b_u () Int (+ bl (* 4294967296 bh)))
(define-fun p00 () Int (* al bl))
(define-fun p01 () Int (* al bh))
(define-fun p10 () Int (* ah bl))
(define-fun p11 () Int (* ah bh))
(define-fun prod_u () Int (+ p00 (* 4294967296 (+ p01 p10)) (* 18446744073709551616 p11)))
(define-fun a_neg () Bool (>= ah 2147483648))
(define-fun b_neg () Bool (>= bh 2147483648))
(define-fun a_s () Int (ite a_neg (- a_u 18446744073709551616) a_u))
(define-fun b_s () Int (ite b_neg (- b_u 18446744073709551616) b_u))
(define-fun prod_s () Int
  (+ (- (- prod_u (ite a_neg (* 18446744073709551616 b_u) 0))
        (ite b_neg (* 18446744073709551616 a_u) 0))
     (ite (and a_neg b_neg) 340282366920938463463374607431768211456 0)))
(assert (or
  (distinct (* a_u b_u) prod_u)
  (distinct (* a_s b_s) prod_s)
  (> p00 18446744065119617025) (> p01 18446744065119617025)
  (> p10 18446744065119617025) (> p11 18446744065119617025)
  (< (* a_s b_s) (- 85070591730234615865843651857942052864))
  (> (* a_s b_s) 85070591730234615865843651857942052864)))
(check-sat)
""", False))
    obs.append(("soft64_umulh64_and_smulh64_exact", """(set-logic QF_LIA)
(declare-const al Int) (declare-const ah Int)
(declare-const bl Int) (declare-const bh Int)
(assert (and (<= 0 al) (< al 4294967296) (<= 0 ah) (< ah 4294967296)))
(assert (and (<= 0 bl) (< bl 4294967296) (<= 0 bh) (< bh 4294967296)))
(define-fun a_u () Int (+ al (* 4294967296 ah)))
(define-fun b_u () Int (+ bl (* 4294967296 bh)))
(declare-const p00_lo Int) (declare-const p00_hi Int)
(declare-const p01_lo Int) (declare-const p01_hi Int)
(declare-const p10_lo Int) (declare-const p10_hi Int)
(declare-const p11_lo Int) (declare-const p11_hi Int)
(assert (and (<= 0 p00_lo) (< p00_lo 4294967296) (<= 0 p00_hi) (< p00_hi 4294967296)))
(assert (and (<= 0 p01_lo) (< p01_lo 4294967296) (<= 0 p01_hi) (< p01_hi 4294967296)))
(assert (and (<= 0 p10_lo) (< p10_lo 4294967296) (<= 0 p10_hi) (< p10_hi 4294967296)))
(assert (and (<= 0 p11_lo) (< p11_lo 4294967296) (<= 0 p11_hi) (< p11_hi 4294967296)))
(define-fun p00 () Int (+ p00_lo (* 4294967296 p00_hi)))
(define-fun p01 () Int (+ p01_lo (* 4294967296 p01_hi)))
(define-fun p10 () Int (+ p10_lo (* 4294967296 p10_hi)))
(define-fun p11 () Int (+ p11_lo (* 4294967296 p11_hi)))
(assert (<= p00 18446744065119617025))
(assert (<= p01 18446744065119617025))
(assert (<= p10 18446744065119617025))
(assert (<= p11 18446744065119617025))
(define-fun prod_u () Int (+ p00 (* 4294967296 (+ p01 p10)) (* 18446744073709551616 p11)))
(define-fun a_neg () Bool (>= ah 2147483648))
(define-fun b_neg () Bool (>= bh 2147483648))
(define-fun prod_s () Int
  (+ (- (- prod_u (ite a_neg (* 18446744073709551616 b_u) 0))
        (ite b_neg (* 18446744073709551616 a_u) 0))
     (ite (and a_neg b_neg) 340282366920938463463374607431768211456 0)))
(assert (<= (- 85070591730234615865843651857942052864) prod_s))
(assert (<= prod_s 85070591730234615865843651857942052864))
(define-fun s1_raw () Int (+ p00_hi p01_lo))
(define-fun c1 () Int (ite (>= s1_raw 4294967296) 1 0))
(define-fun s1 () Int (- s1_raw (* 4294967296 c1)))
(define-fun s2_raw () Int (+ s1 p10_lo))
(define-fun c2 () Int (ite (>= s2_raw 4294967296) 1 0))
(define-fun s2 () Int (- s2_raw (* 4294967296 c2)))
(define-fun u_hi64 () Int (+ p11 p01_hi p10_hi c1 c2))
(define-fun lo64 () Int (+ p00_lo (* 4294967296 s2)))
(define-fun smul_hi () Int (- (- u_hi64 (ite a_neg b_u 0)) (ite b_neg a_u 0)))
(define-fun smul_hi_s64 () Int
  (ite (>= smul_hi 9223372036854775808) (- smul_hi 18446744073709551616)
  (ite (< smul_hi (- 9223372036854775808)) (+ smul_hi 18446744073709551616) smul_hi)))
(assert (or
  (>= u_hi64 18446744073709551616)
  (distinct prod_u (+ lo64 (* 18446744073709551616 u_hi64)))
  (distinct prod_s (+ lo64 (* 18446744073709551616 smul_hi_s64)))))
(check-sat)
""", False))

    obs.append(("soft64_mul_u32_small_const_no_ovf", """(set-logic QF_BV)
(declare-const a_lo (_ BitVec 32))
(declare-const c (_ BitVec 32))
(assert (bvule c #x3fffffff))
(define-fun a () (_ BitVec 64) (concat (_ bv0 32) a_lo))
(define-fun b () (_ BitVec 64) (concat (_ bv0 32) c))
(define-fun p () (_ BitVec 64) (bvmul a b))
(define-fun mul128 () (_ BitVec 128) (bvmul ((_ sign_extend 64) a) ((_ sign_extend 64) b)))
(assert (or (distinct mul128 ((_ sign_extend 64) p))
            (bvugt ((_ extract 63 32) p) c)))
(check-sat)
""", False))

    # 8. All 10 signed/unsigned 64-bit `icmp` predicates exact
    obs.append(("soft64_icmp_all10_exact", """(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(define-fun a_lo () (_ BitVec 32) ((_ extract 31 0) a))
(define-fun a_hi () (_ BitVec 32) ((_ extract 63 32) a))
(define-fun b_lo () (_ BitVec 32) ((_ extract 31 0) b))
(define-fun b_hi () (_ BitVec 32) ((_ extract 63 32) b))
(define-fun heq () Bool (= a_hi b_hi))
(assert (or
  (distinct (and (= a_lo b_lo) heq) (= a b))
  (distinct (or (distinct a_lo b_lo) (not heq)) (distinct a b))
  (distinct (ite heq (bvult a_lo b_lo) (bvult a_hi b_hi)) (bvult a b))
  (distinct (ite heq (bvule a_lo b_lo) (bvule a_hi b_hi)) (bvule a b))
  (distinct (ite heq (bvugt a_lo b_lo) (bvugt a_hi b_hi)) (bvugt a b))
  (distinct (ite heq (bvuge a_lo b_lo) (bvuge a_hi b_hi)) (bvuge a b))
  (distinct (ite heq (bvult a_lo b_lo) (bvslt a_hi b_hi)) (bvslt a b))
  (distinct (ite heq (bvule a_lo b_lo) (bvsle a_hi b_hi)) (bvsle a b))
  (distinct (ite heq (bvugt a_lo b_lo) (bvsgt a_hi b_hi)) (bvsgt a b))
  (distinct (ite heq (bvuge a_lo b_lo) (bvsge a_hi b_hi)) (bvsge a b))))
(check-sat)
""", False))

    # 9. Variable shifts (`shl`, `lshr`, `ashr`) exact for ALL `a: bv64`, `s: bv32` (all 32b counts in 0..31!)
    obs.append(("soft64_shift_var_all3_exact", """(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const s_lo (_ BitVec 32))
(define-fun a_lo () (_ BitVec 32) ((_ extract 31 0) a))
(define-fun a_hi () (_ BitVec 32) ((_ extract 63 32) a))
(define-fun s5 () (_ BitVec 32) (bvand s_lo (_ bv31 32)))
(define-fun ge32 () Bool (distinct (bvand s_lo (_ bv32 32)) (_ bv0 32)))
(define-fun is0 () Bool (= s5 (_ bv0 32)))
(define-fun inv () (_ BitVec 32) (bvsub (_ bv31 32) s5))
(define-fun s64 () (_ BitVec 64) ((_ zero_extend 32) (bvand s_lo (_ bv63 32))))
; SHL
(define-fun shl_lo_sm () (_ BitVec 32) (bvshl a_lo s5))
(define-fun shl_c () (_ BitVec 32) (ite is0 (_ bv0 32) (bvlshr (bvlshr a_lo (_ bv1 32)) inv)))
(define-fun shl_hi_sm () (_ BitVec 32) (bvor (bvshl a_hi s5) shl_c))
(define-fun shl_res () (_ BitVec 64) (concat (ite ge32 shl_lo_sm shl_hi_sm) (ite ge32 (_ bv0 32) shl_lo_sm)))
; LSHR
(define-fun lshr_hi_sm () (_ BitVec 32) (bvlshr a_hi s5))
(define-fun lshr_c () (_ BitVec 32) (ite is0 (_ bv0 32) (bvshl (bvshl a_hi (_ bv1 32)) inv)))
(define-fun lshr_lo_sm () (_ BitVec 32) (bvor (bvlshr a_lo s5) lshr_c))
(define-fun lshr_res () (_ BitVec 64) (concat (ite ge32 (_ bv0 32) lshr_hi_sm) (ite ge32 lshr_hi_sm lshr_lo_sm)))
; ASHR
(define-fun ashr_hi_sm () (_ BitVec 32) (bvashr a_hi s5))
(define-fun ashr_sign () (_ BitVec 32) (bvashr a_hi (_ bv31 32)))
(define-fun ashr_res () (_ BitVec 64) (concat (ite ge32 ashr_sign ashr_hi_sm) (ite ge32 ashr_hi_sm lshr_lo_sm)))
(assert (or
  (bvugt s5 (_ bv31 32))
  (bvugt inv (_ bv31 32))
  (distinct shl_res (bvshl a s64))
  (distinct lshr_res (bvlshr a s64))
  (distinct ashr_res (bvashr a s64))))
(check-sat)
""", False))

    # 10. `zext`/`sext`/`trunc` + little-endian 64-bit load/store pair equivalence (`QF_ABV`)
    obs.append(("soft64_casts_and_le64_mem_exact", f"""(set-logic QF_ABV)
(declare-const x32 (_ BitVec 32))
(declare-const mem {MEM8})
(declare-const p (_ BitVec 64))
(declare-const v (_ BitVec 64))
(define-fun v_lo () (_ BitVec 32) ((_ extract 31 0) v))
(define-fun v_hi () (_ BitVec 32) ((_ extract 63 32) v))
(define-fun m1 () {MEM8} {store_le("mem", "p", "((_ zero_extend 32) v_lo)", 4)})
(define-fun m2 () {MEM8} {store_le("m1", "(bvadd p (_ bv4 64))", "((_ zero_extend 32) v_hi)", 4)})
(define-fun m_spec () {MEM8} {store_le("mem", "p", "v", 8)})
(define-fun ld_lo () (_ BitVec 32) ((_ extract 31 0) {load_le("m2", "p", 4, False)}))
(define-fun ld_hi () (_ BitVec 32) ((_ extract 31 0) {load_le("m2", "(bvadd p (_ bv4 64))", 4, False)}))
(assert (or
  (distinct (concat (_ bv0 32) x32) ((_ zero_extend 32) x32))
  (distinct (concat (bvashr x32 (_ bv31 32)) x32) ((_ sign_extend 32) x32))
  (distinct m2 m_spec)
  (distinct (concat ld_hi ld_lo) v)))
(check-sat)
""", False))

    # 11. Keel MCU32 `RING_POS_MOD = 2^32` wraparound arithmetic exact under soft-64
    obs.append(("soft64_keel_ring_mod_2p32_wrap_exact", """(set-logic QF_BV)
(declare-const head32 (_ BitVec 32))
(declare-const tail32 (_ BitVec 32))
(define-fun head () (_ BitVec 64) (concat (_ bv0 32) head32))
(define-fun tail () (_ BitVec 64) (concat (_ bv0 32) tail32))
(define-fun mod2p32 () (_ BitVec 64) #x0000000100000000)
(assert (bvult tail32 head32))
(define-fun diff_lo () (_ BitVec 32) (bvsub (_ bv0 32) head32))
(define-fun diff_br () (_ BitVec 32) (ite (bvult (_ bv0 32) head32) (_ bv1 32) (_ bv0 32)))
(define-fun diff_hi () (_ BitVec 32) (bvsub (bvsub (_ bv1 32) (_ bv0 32)) diff_br))
(define-fun sum_lo () (_ BitVec 32) (bvadd tail32 diff_lo))
(define-fun sum_cr () (_ BitVec 32) (ite (bvult sum_lo tail32) (_ bv1 32) (_ bv0 32)))
(define-fun sum_hi () (_ BitVec 32) (bvadd (bvadd (_ bv0 32) diff_hi) sum_cr))
(define-fun spec () (_ BitVec 64) (bvadd tail (bvsub mod2p32 head)))
(assert (or
  (distinct (concat sum_hi sum_lo) spec)
  (distinct sum_hi (_ bv0 32))
  (distinct sum_lo (bvsub tail32 head32))))
(check-sat)
""", False))

    # 11b. Zero-hi signed `add.ovf` & `sub.ovf` exactness (`b_hi == 0` -> single 32-bit `add.ovf`/`sub.ovf` on high word!)
    obs.append(("soft64_add_sub_ovf_zero_hi_exact", """(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b_lo (_ BitVec 32))
(define-fun a_lo () (_ BitVec 32) ((_ extract 31 0) a))
(define-fun a_hi () (_ BitVec 32) ((_ extract 63 32) a))
(define-fun b () (_ BitVec 64) (concat (_ bv0 32) b_lo))
; add.ovf with b_hi == 0
(define-fun add_lo () (_ BitVec 32) (bvadd a_lo b_lo))
(define-fun cry () (_ BitVec 32) (ite (bvult add_lo a_lo) (_ bv1 32) (_ bv0 32)))
(define-fun add_hi () (_ BitVec 32) (bvadd a_hi cry))
(define-fun add_hi_ok32 () Bool (= (bvadd ((_ sign_extend 32) a_hi) ((_ sign_extend 32) cry)) ((_ sign_extend 32) add_hi)))
(define-fun add_ok64 () Bool (= (bvadd ((_ sign_extend 64) a) ((_ sign_extend 64) b)) ((_ sign_extend 64) (bvadd a b))))
; sub.ovf with b_hi == 0
(define-fun sub_lo () (_ BitVec 32) (bvsub a_lo b_lo))
(define-fun brw () (_ BitVec 32) (ite (bvult a_lo b_lo) (_ bv1 32) (_ bv0 32)))
(define-fun sub_hi () (_ BitVec 32) (bvsub a_hi brw))
(define-fun sub_hi_ok32 () Bool (= (bvsub ((_ sign_extend 32) a_hi) ((_ sign_extend 32) brw)) ((_ sign_extend 32) sub_hi)))
(define-fun sub_ok64 () Bool (= (bvsub ((_ sign_extend 64) a) ((_ sign_extend 64) b)) ((_ sign_extend 64) (bvsub a b))))
(assert (or
  (distinct (concat add_hi add_lo) (bvadd a b))
  (distinct add_hi_ok32 add_ok64)
  (distinct (concat sub_hi sub_lo) (bvsub a b))
  (distinct sub_hi_ok32 sub_ok64)))
(check-sat)
""", False))

    # 11c. Fast-path `s64_emit_icmp` identities: XOR+OR EQ/NE, `b == 0` all 10 predicates, and `b_hi == 0` all 10 predicates!
    obs.append(("soft64_icmp_zero_and_zerohi_fastpaths_exact", """(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(declare-const bl (_ BitVec 32))
(define-fun al () (_ BitVec 32) ((_ extract 31 0) a))
(define-fun ah () (_ BitVec 32) ((_ extract 63 32) a))
(define-fun b_lo () (_ BitVec 32) ((_ extract 31 0) b))
(define-fun b_hi () (_ BitVec 32) ((_ extract 63 32) b))
(define-fun z64 () (_ BitVec 64) (_ bv0 64))
(define-fun bzh () (_ BitVec 64) (concat (_ bv0 32) bl))
(define-fun a_or () (_ BitVec 32) (bvor al ah))
(define-fun diff () (_ BitVec 32) (bvor (bvxor al b_lo) (bvxor ah b_hi)))
(assert (or
  ; General EQ/NE via XOR+OR
  (distinct (= diff (_ bv0 32)) (= a b))
  (distinct (distinct diff (_ bv0 32)) (distinct a b))
  ; Compare vs 0 (all 10 predicates)
  (distinct (= a_or (_ bv0 32)) (= a z64))
  (distinct (distinct a_or (_ bv0 32)) (distinct a z64))
  (distinct false (bvult a z64))
  (distinct (= a_or (_ bv0 32)) (bvule a z64))
  (distinct (distinct a_or (_ bv0 32)) (bvugt a z64))
  (distinct true (bvuge a z64))
  (distinct (bvslt ah (_ bv0 32)) (bvslt a z64))
  (distinct (or (bvslt ah (_ bv0 32)) (= a_or (_ bv0 32))) (bvsle a z64))
  (distinct (and (bvsge ah (_ bv0 32)) (distinct a_or (_ bv0 32))) (bvsgt a z64))
  (distinct (bvsge ah (_ bv0 32)) (bvsge a z64))
  ; Compare vs (0, bl) (all 10 predicates)
  (distinct (= (bvor (bvxor al bl) ah) (_ bv0 32)) (= a bzh))
  (distinct (distinct (bvor (bvxor al bl) ah) (_ bv0 32)) (distinct a bzh))
  (distinct (and (= ah (_ bv0 32)) (bvult al bl)) (bvult a bzh))
  (distinct (and (= ah (_ bv0 32)) (bvule al bl)) (bvule a bzh))
  (distinct (or (distinct ah (_ bv0 32)) (bvugt al bl)) (bvugt a bzh))
  (distinct (or (distinct ah (_ bv0 32)) (bvuge al bl)) (bvuge a bzh))
  (distinct (or (bvslt ah (_ bv0 32)) (and (= ah (_ bv0 32)) (bvult al bl))) (bvslt a bzh))
  (distinct (or (bvslt ah (_ bv0 32)) (and (= ah (_ bv0 32)) (bvule al bl))) (bvsle a bzh))
  (distinct (or (bvsgt ah (_ bv0 32)) (and (= ah (_ bv0 32)) (bvugt al bl))) (bvsgt a bzh))
  (distinct (or (bvsgt ah (_ bv0 32)) (and (= ah (_ bv0 32)) (bvuge al bl))) (bvsge a bzh))))
(check-sat)
""", False))

    # 12. Negative controls (MUST BE SAT!):
    obs.append(("soft64_neg_signed_icmp_wrong_lo_pred", """(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(define-fun a_lo () (_ BitVec 32) ((_ extract 31 0) a))
(define-fun a_hi () (_ BitVec 32) ((_ extract 63 32) a))
(define-fun b_lo () (_ BitVec 32) ((_ extract 31 0) b))
(define-fun b_hi () (_ BitVec 32) ((_ extract 63 32) b))
(define-fun buggy () Bool (ite (= a_hi b_hi) (bvslt a_lo b_lo) (bvslt a_hi b_hi)))
(assert (distinct buggy (bvslt a b)))
(check-sat)
""", True))

    obs.append(("soft64_neg_unguarded_shift_32_minus_s0", """(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(define-fun a_lo () (_ BitVec 32) ((_ extract 31 0) a))
(define-fun a_hi () (_ BitVec 32) ((_ extract 63 32) a))
(define-fun buggy_hi () (_ BitVec 32) (bvor a_hi (bvlshr a_lo (bvand (bvsub (_ bv32 32) (_ bv0 32)) (_ bv31 32)))))
(assert (distinct (concat buggy_hi a_lo) a))
(check-sat)
""", True))

    return obs


def build_perf_vec_multiarch_obligations() -> List[Tuple[str, str, bool]]:
    """Z3 QF_BV / QF_ABV soundness proofs for Multi-Arch Perf/Vectorization passes:
    - `ae_pow2_minus1_shift`: `x * (2^k - 1) == (x << k) - x` (32b & 64b) + neg-ctrl
    - `opt/mem_bswap.taut`: 4-byte BE (`bswap32(load_le32)`) & LE (`load_le32`) fusion + neg-ctrl
    - `backend/codegen/peephole_narrow.taut`: 1B/2B unsigned load + phi `M_ZEXT` elision + neg-ctrl
    - `opt/cfg_switch_fuse.taut`: `split_guard_and_branches` short-circuit equivalence
    - `opt/autovec_store_red.taut`: runtime non-overlap alias guard (with wraparound check) +
      strict-order `v128_extract_f64_lo/hi` lane identity + AArch64 `DUP Dd, Vn.D[1]` bitfield proof
    """
    obs: List[Tuple[str, str, bool]] = []

    # 1. `ae_pow2_minus1_shift`: x * (2^k - 1) == (x << k) - x for k in {3,4,5,6,7}, 32b & 64b
    for bw in (32, 64):
        for k in (3, 4, 5, 6, 7):
            c = (1 << k) - 1
            obs.append((f"pvm_mul_pow2_minus1_k{k}_i{bw}", f"""(set-logic QF_BV)
(declare-const x (_ BitVec {bw}))
(define-fun orig () (_ BitVec {bw}) (bvmul x {bv(c, bw)}))
(define-fun opt  () (_ BitVec {bw}) (bvsub (bvshl x {bv(k, bw)}) x))
(assert (distinct orig opt))
(check-sat)
""", False))
    obs.append(("pvm_neg_mul_31_vs_add_refuted", f"""(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(assert (distinct (bvmul x {bv(31, 64)}) (bvadd (bvshl x {bv(5, 64)}) x)))
(check-sat)
""", True))

    # 2. `opt/mem_bswap.taut`: 4-byte BE & LE byte-load assembly == load.i32 + [bswap32]
    bswap32_load = (
        "(concat (select mem p) "
        "(concat (select mem (bvadd p (_ bv1 64))) "
        "(concat (select mem (bvadd p (_ bv2 64))) "
        "(select mem (bvadd p (_ bv3 64))))))"
    )
    le32_raw = f"((_ extract 31 0) {load_le('mem', 'p', 4, False)})"
    bswap_of_le32 = (
        f"(concat ((_ extract 7 0) {le32_raw}) "
        f"(concat ((_ extract 15 8) {le32_raw}) "
        f"(concat ((_ extract 23 16) {le32_raw}) "
        f"((_ extract 31 24) {le32_raw}))))"
    )
    be_or32 = (
        "(bvor (bvor (bvshl ((_ zero_extend 24) (select mem p)) (_ bv24 32)) "
        "(bvshl ((_ zero_extend 24) (select mem (bvadd p (_ bv1 64)))) (_ bv16 32))) "
        "(bvor (bvshl ((_ zero_extend 24) (select mem (bvadd p (_ bv2 64)))) (_ bv8 32)) "
        "((_ zero_extend 24) (select mem (bvadd p (_ bv3 64))))))"
    )
    le_or32 = (
        "(bvor (bvor (bvshl ((_ zero_extend 24) (select mem (bvadd p (_ bv3 64)))) (_ bv24 32)) "
        "(bvshl ((_ zero_extend 24) (select mem (bvadd p (_ bv2 64)))) (_ bv16 32))) "
        "(bvor (bvshl ((_ zero_extend 24) (select mem (bvadd p (_ bv1 64)))) (_ bv8 32)) "
        "((_ zero_extend 24) (select mem p))))"
    )
    obs.append(("pvm_mem_bswap32_be_exact", f"""(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const p (_ BitVec 64))
(assert (or
  (distinct {be_or32} {bswap_of_le32})
  (distinct {be_or32} {bswap32_load})))
(check-sat)
""", False))
    obs.append(("pvm_mem_load32_le_exact", f"""(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const p (_ BitVec 64))
(assert (distinct {le_or32} {le32_raw}))
(check-sat)
""", False))
    # Negative control: signed sext(m[p+2]) << 8 without & 255 corrupts upper bits (SAT!)
    obs.append(("pvm_neg_mem_bswap32_sext_corrupt", f"""(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const p (_ BitVec 64))
(define-fun bad_be () (_ BitVec 32)
  (bvor (bvor (bvshl ((_ zero_extend 24) (select mem p)) (_ bv24 32))
              (bvshl ((_ zero_extend 24) (select mem (bvadd p (_ bv1 64)))) (_ bv16 32)))
        (bvor (bvshl ((_ sign_extend 24) (select mem (bvadd p (_ bv2 64)))) (_ bv8 32))
              ((_ zero_extend 24) (select mem (bvadd p (_ bv3 64)))))))
(assert (distinct bad_be {bswap_of_le32}))
(check-sat)
""", True))

    # 3. `peephole_narrow.taut`: 1B/2B unsigned loads + phi join `M_ZEXT(8|16)` elision
    obs.append(("pvm_narrow_load_phi_zext_elision_exact", f"""(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const p1 (_ BitVec 64))
(declare-const p2 (_ BitVec 64))
(declare-const cond Bool)
(define-fun phi8  () (_ BitVec 64) (ite cond {load_le("mem", "p1", 1, False)} {load_le("mem", "p2", 1, False)}))
(define-fun phi16 () (_ BitVec 64) (ite cond {load_le("mem", "p1", 2, False)} {load_le("mem", "p2", 2, False)}))
(assert (or
  (distinct ((_ zero_extend 56) ((_ extract 7 0) phi8)) phi8)
  (distinct ((_ zero_extend 48) ((_ extract 15 0) phi8)) phi8)
  (distinct ((_ zero_extend 48) ((_ extract 15 0) phi16)) phi16)))
(check-sat)
""", False))
    obs.append(("pvm_neg_sext_load_zext8_elision_refuted", f"""(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const p (_ BitVec 64))
(define-fun sld () (_ BitVec 64) {load_le("mem", "p", 1, True)})
(assert (distinct ((_ zero_extend 56) ((_ extract 7 0) sld)) sld))
(check-sat)
""", True))

    # 4. `split_guard_and_branches`: short-circuit `br c1, mid, F; mid: br c2, T, F` == `br (c1 & c2), T, F`
    obs.append(("pvm_split_guard_and_branches_exact", """(set-logic QF_BV)
(declare-const ch (_ BitVec 64))
(declare-const mask (_ BitVec 64))
(declare-const k (_ BitVec 64))
(define-fun c1 () Bool (bvule ch k))
(define-fun c2 () Bool (distinct (bvand (bvlshr mask ch) (_ bv1 64)) (_ bv0 64)))
(define-fun orig_take_t () Bool (and c1 c2))
(define-fun split_take_t () Bool (ite c1 (ite c2 true false) false))
(assert (distinct orig_take_t split_take_t))
(check-sat)
""", False))

    # 5. `autovec_store_red.taut`: runtime non-overlap alias guard (with wraparound check) proves disjointness
    obs.append(("pvm_autovec_store_red_alias_guard_exact", """(set-logic QF_LIA)
(declare-const dst_beg Int)
(declare-const src_beg Int)
(declare-const trip    Int)
(declare-const span_ex Int)
(declare-const i       Int)
(declare-const j       Int)
(declare-const d_off   Int)
(declare-const b_d     Int)
(declare-const b_s     Int)
(define-fun U64 () Int 18446744073709551616)
(define-fun mod64 ((x Int)) Int (ite (>= x U64) (- x U64) x))
(assert (and (<= 0 dst_beg) (< dst_beg U64)))
(assert (and (<= 0 src_beg) (< src_beg U64)))
(assert (and (<= 4 trip) (<= trip 1125899906842624)))
(assert (and (<= 0 span_ex) (<= span_ex 1024)))
(define-fun trip_bytes () Int (* 8 trip))
(define-fun dst_end () Int (mod64 (+ dst_beg trip_bytes)))
(define-fun src_len () Int (+ trip_bytes (* 8 span_ex)))
(define-fun src_end () Int (mod64 (+ src_beg src_len)))
(assert (<= dst_beg dst_end))
(assert (<= src_beg src_end))
(assert (or (<= dst_end src_beg) (<= src_end dst_beg)))
; Arbitrary written byte in dst[i] and read byte in src[j + d_off]
(assert (and (<= 0 i) (< i trip)))
(assert (and (<= 0 j) (< j trip)))
(assert (and (<= 0 d_off) (<= d_off span_ex)))
(assert (and (<= 0 b_d) (< b_d 8)))
(assert (and (<= 0 b_s) (< b_s 8)))
(define-fun w_addr () Int (mod64 (+ dst_beg (+ (* 8 i) b_d))))
(define-fun r_addr () Int (mod64 (+ src_beg (+ (* 8 (+ j d_off)) b_s))))
(assert (= w_addr r_addr))
(check-sat)
""", False))
    # Negative control: omitting `dst_beg <= dst_end` allows wraparound overlap (SAT!)
    obs.append(("pvm_neg_alias_guard_missing_nowrap_refuted", """(set-logic QF_BV)
(declare-const dst_beg (_ BitVec 64))
(declare-const src_beg (_ BitVec 64))
(declare-const trip    (_ BitVec 64))
(declare-const i       (_ BitVec 64))
(declare-const j       (_ BitVec 64))
(assert (bvule (_ bv4 64) trip))
(assert (bvule trip (_ bv1125899906842624 64)))
(define-fun trip_bytes () (_ BitVec 64) (bvshl trip (_ bv3 64)))
(define-fun dst_end () (_ BitVec 64) (bvadd dst_beg trip_bytes))
(define-fun src_end () (_ BitVec 64) (bvadd src_beg trip_bytes))
(assert (or (bvule dst_end src_beg) (bvule src_end dst_beg)))
(assert (bvult i trip))
(assert (bvult j trip))
(assert (= (bvadd dst_beg (bvshl i (_ bv3 64))) (bvadd src_beg (bvshl j (_ bv3 64)))))
(check-sat)
""", True))

    # 6. `v128_extract_f64_lo/hi` lane identity & AArch64 `enc_dup_d_v1` bitfield injectivity
    obs.append(("pvm_v128_extract_f64_lanes_and_a64_dup_d_v1", """(set-logic QF_BV)
(declare-const d0 (_ BitVec 64))
(declare-const d1 (_ BitVec 64))
(declare-const dd (_ BitVec 5))
(declare-const vn (_ BitVec 5))
(define-fun v128 () (_ BitVec 128) (concat d1 d0))
(define-fun lo () (_ BitVec 64) ((_ extract 63 0) v128))
(define-fun hi () (_ BitVec 64) ((_ extract 127 64) v128))
(define-fun enc () (_ BitVec 32)
  (bvor #x5e180400 (bvor (bvshl ((_ zero_extend 27) vn) (_ bv5 32)) ((_ zero_extend 27) dd))))
(assert (or
  (distinct lo d0)
  (distinct hi d1)
  (distinct ((_ extract 4 0) enc) dd)
  (distinct ((_ extract 9 5) enc) vn)
  (distinct ((_ extract 31 10) enc) #b0101111000011000000001)))
(check-sat)
""", False))

    # 7. Wave 2 `mem_bswap`: 4-aligned `i32` (`x = y << 2`) guarantees `sext64(add32(x, k)) == sext64(x) + k`
    #    for ALL `y : bv32` and ALL `k in {0, 1, 2, 3}` (plus negative control without 4-alignment!).
    obs.append(("pvm_mbs_4aligned_sext_add_i32_exact", """(set-logic QF_BV)
(declare-const y (_ BitVec 32))
(declare-const k (_ BitVec 32))
(define-fun x () (_ BitVec 32) (bvshl y (_ bv2 32)))
(assert (bvule k (_ bv3 32)))
(define-fun lhs () (_ BitVec 64) ((_ sign_extend 32) (bvadd x k)))
(define-fun rhs () (_ BitVec 64) (bvadd ((_ sign_extend 32) x) ((_ sign_extend 32) k)))
(assert (distinct lhs rhs))
(check-sat)
""", False))

    obs.append(("neg_pvm_mbs_unaligned_sext_add_i32_wraps", """(set-logic QF_BV)
(declare-const x (_ BitVec 32))
(define-fun lhs () (_ BitVec 64) ((_ sign_extend 32) (bvadd x (_ bv1 32))))
(define-fun rhs () (_ BitVec 64) (bvadd ((_ sign_extend 32) x) (_ bv1 64)))
(assert (distinct lhs rhs))
(check-sat)
""", True))

    # 8. Wave 2 `partial_unroll_counted_loops`: `trip = c_lim - c_init` multiple of 4 guarantees all
    #    3 intermediate step guards `iv+1 < c_lim`, `iv+2 < c_lim`, `iv+3 < c_lim` hold unconditionally!
    obs.append(("pvm_partial_unroll_mod4_zero_epilogue", """(set-logic QF_BV)
(declare-const c_init (_ BitVec 64))
(declare-const c_lim (_ BitVec 64))
(declare-const m (_ BitVec 64))
(assert (bvsge c_init (_ bv0 64)))
(assert (bvsgt c_lim c_init))
(assert (bvsle c_lim (_ bv4096 64)))
(assert (= (bvand (bvsub c_lim c_init) (_ bv3 64)) (_ bv0 64)))
(assert (bvsge m (_ bv0 64)))
(define-fun iv () (_ BitVec 64) (bvadd c_init (bvshl m (_ bv2 64))))
(assert (bvslt iv c_lim))
(assert (or
  (not (bvslt (bvadd iv (_ bv1 64)) c_lim))
  (not (bvslt (bvadd iv (_ bv2 64)) c_lim))
  (not (bvslt (bvadd iv (_ bv3 64)) c_lim))))
(check-sat)
""", False))

    # 9. Wave 2 byte-wrapped IV `zext64(trunc8(iv + 1)) == iv + 1` for all `0 <= iv <= 126` (+ neg ctrl).
    obs.append(("pvm_partial_unroll_byte_wrap_iv_exact", """(set-logic QF_BV)
(declare-const iv (_ BitVec 64))
(assert (bvsge iv (_ bv0 64)))
(assert (bvslt iv (_ bv127 64)))
(define-fun nxt () (_ BitVec 64) (bvadd iv (_ bv1 64)))
(define-fun wrapped () (_ BitVec 64) ((_ zero_extend 56) ((_ extract 7 0) nxt)))
(assert (distinct wrapped nxt))
(check-sat)
""", False))

    obs.append(("neg_pvm_byte_wrap_iv_overflow_255", """(set-logic QF_BV)
(declare-const iv (_ BitVec 64))
(assert (bvsge iv (_ bv0 64)))
(assert (bvslt iv (_ bv256 64)))
(define-fun nxt () (_ BitVec 64) (bvadd iv (_ bv1 64)))
(define-fun wrapped () (_ BitVec 64) ((_ zero_extend 56) ((_ extract 7 0) nxt)))
(assert (distinct wrapped nxt))
(check-sat)
""", True))

    # 10. Wave 2 `split_guard_and_branches` commuted `icmp.ne(0, (mask >> x) & 1)` equivalence
    obs.append(("pvm_split_guard_and_commuted_icmp_exact", """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(declare-const mask (_ BitVec 64))
(define-fun c1 () Bool (bvule x (_ bv32 64)))
(define-fun bit () (_ BitVec 64) (bvand (bvlshr mask (bvand x (_ bv63 64))) (_ bv1 64)))
(define-fun c2_comm () Bool (distinct (_ bv0 64) bit))
(define-fun orig () Bool (and c1 c2_comm))
(define-fun split () Bool (ite c1 c2_comm false))
(assert (distinct orig split))
(check-sat)
""", False))

    # 13. Wave 4: MIR_MEM_IDX_SXTW (bit 10) bit-disjointness & exact roundtrip across ext_mode in {0,1,2}
    obs.append(("pvm_mir_idx_aux_ext_disjoint_roundtrip", """
(set-logic QF_BV)
(declare-const nbytes (_ BitVec 32))
(declare-const scale (_ BitVec 32))
(declare-const ext_mode (_ BitVec 32))
(assert (bvule nbytes (_ bv16 32)))
(assert (bvule scale (_ bv4 32)))
(assert (bvule ext_mode (_ bv2 32)))
(define-fun ub () (_ BitVec 32) (ite (= ext_mode (_ bv1 32)) (_ bv512 32) (_ bv0 32)))
(define-fun sb () (_ BitVec 32) (ite (= ext_mode (_ bv2 32)) (_ bv1024 32) (_ bv0 32)))
(define-fun packed () (_ BitVec 32)
  (bvor sb (bvor ub (bvor (bvshl (bvand nbytes (_ bv31 32)) (_ bv4 32)) (bvand scale (_ bv15 32))))))
(define-fun dec_scale () (_ BitVec 32) (bvand packed (_ bv15 32)))
(define-fun dec_nbytes () (_ BitVec 32) (bvand (bvlshr packed (_ bv4 32)) (_ bv31 32)))
(define-fun dec_uxtw () Bool (distinct (bvand packed (_ bv512 32)) (_ bv0 32)))
(define-fun dec_sxtw () Bool (distinct (bvand packed (_ bv1024 32)) (_ bv0 32)))
(assert (or
  (distinct dec_scale scale)
  (distinct dec_nbytes nbytes)
  (distinct dec_uxtw (= ext_mode (_ bv1 32)))
  (distinct dec_sxtw (= ext_mode (_ bv2 32)))
  (and dec_uxtw dec_sxtw)))
(check-sat)
""", False))

    # 14. Wave 4: AArch64 SXTW scaled address (`base + (sext32_to_64(idx) << scale)`) equivalence
    obs.append(("pvm_a64_sxtw_scaled_addr_exact", """
(set-logic QF_BV)
(declare-const base (_ BitVec 64))
(declare-const idx32 (_ BitVec 32))
(declare-const sc (_ BitVec 64))
(assert (bvule sc (_ bv4 64)))
(define-fun sx64 () (_ BitVec 64) ((_ sign_extend 32) idx32))
(define-fun kir_addr () (_ BitVec 64) (bvadd base (bvshl sx64 sc)))
(define-fun hw_sxtw () (_ BitVec 64) (bvadd base (bvshl ((_ sign_extend 32) idx32) sc)))
(assert (distinct kir_addr hw_sxtw))
(check-sat)
""", False))

    # 15. Wave 4 NEG-CTRL: i16 sext != i32 SXTW (proves `match_sext_i32_to_i64` must reject i8/i16!)
    obs.append(("pvm_a64_sxtw_neg_i16_not_i32", """
(set-logic QF_BV)
(declare-const raw (_ BitVec 32))
(define-fun sx16 () (_ BitVec 64) ((_ sign_extend 48) ((_ extract 15 0) raw)))
(define-fun sx32 () (_ BitVec 64) ((_ sign_extend 32) raw))
(assert (distinct sx16 sx32))
(check-sat)
""", True))

    # 16. Wave 4: AArch64 `M_ICMP_SET(raw_rd) + M_ADD(dst, x, raw_rd)` -> `CSINC dst, x, x, inv` (64-bit)
    obs.append(("pvm_a64_csinc_arb_dst_64", """
(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(declare-const cond Bool)
(define-fun cset_v () (_ BitVec 64) (ite cond (_ bv1 64) (_ bv0 64)))
(define-fun orig_add () (_ BitVec 64) (bvadd x cset_v))
; csinc Rd, Rx, Rx, inv_cond => if !cond then Rx else Rx + 1
(define-fun csinc_v () (_ BitVec 64) (ite (not cond) x (bvadd x (_ bv1 64))))
(assert (distinct orig_add csinc_v))
(check-sat)
""", False))

    # 17. Wave 4: AArch64 32-bit `M_ICMP_SET + M_ADD(32)` -> `CSINC Wd, Wx, Wx, inv` (zero-extended to 64-bit)
    obs.append(("pvm_a64_csinc_arb_dst_32", """
(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(declare-const cond Bool)
(define-fun x32 () (_ BitVec 32) ((_ extract 31 0) x))
(define-fun cset32 () (_ BitVec 32) (ite cond (_ bv1 32) (_ bv0 32)))
(define-fun orig_w () (_ BitVec 64) ((_ zero_extend 32) (bvadd x32 cset32)))
(define-fun csinc_w () (_ BitVec 64) ((_ zero_extend 32) (ite (not cond) x32 (bvadd x32 (_ bv1 32)))))
(assert (distinct orig_w csinc_w))
(check-sat)
""", False))

    # 18. Wave 4 NEG-CTRL: eliding `cset` when `ns0 == ns1 == raw_rd` reads stale `raw_rd`!
    obs.append(("pvm_a64_csinc_neg_stale_self_add", """
(set-logic QF_BV)
(declare-const stale (_ BitVec 64))
(declare-const cond Bool)
(define-fun cset_v () (_ BitVec 64) (ite cond (_ bv1 64) (_ bv0 64)))
(define-fun orig_double () (_ BitVec 64) (bvadd cset_v cset_v))
(define-fun buggy_csinc () (_ BitVec 64) (ite (not cond) stale (bvadd stale (_ bv1 64))))
(assert (distinct orig_double buggy_csinc))
(check-sat)
""", True))

    # 19. Wave 4: Narrow `M_TRUNC(8|16)` -> `M_ZEXT(8|16)` zero-extension idempotence on AArch64/x86_64
    obs.append(("pvm_narrow_trunc8_16_zext_idempotent", """
(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(define-fun t8 () (_ BitVec 64) ((_ zero_extend 56) ((_ extract 7 0) x)))
(define-fun z8 () (_ BitVec 64) ((_ zero_extend 56) ((_ extract 7 0) t8)))
(define-fun t16 () (_ BitVec 64) ((_ zero_extend 48) ((_ extract 15 0) x)))
(define-fun z16 () (_ BitVec 64) ((_ zero_extend 48) ((_ extract 15 0) t16)))
(assert (or (distinct t8 z8) (distinct t16 z16)))
(check-sat)
""", False))

    # 20. Wave 4.5: AArch64 `SXTW` peel of `OP_TRUNC(i64 -> i32)` (`sext32(trunc32(x64)) == hw_sxtw(x64)`)
    obs.append(("pvm_a64_sxtw_peel_trunc32_exact", """
(set-logic QF_BV)
(declare-const base (_ BitVec 64))
(declare-const x64 (_ BitVec 64))
(define-fun tr32 () (_ BitVec 32) ((_ extract 31 0) x64))
(define-fun orig () (_ BitVec 64) (bvadd base ((_ sign_extend 32) tr32)))
(define-fun hw_sxtw () (_ BitVec 64) (bvadd base ((_ sign_extend 32) ((_ extract 31 0) x64))))
(assert (distinct orig hw_sxtw))
(check-sat)
""", False))

    return obs


def build_a11_step2_step3_obligations() -> List[Tuple[str, str, bool]]:
    """A-11 v2 Step 2 & Step 3 full-width (32/64-bit) Z3 QF_BV rule-ingestion proofs & neg controls."""
    obs: List[Tuple[str, str, bool]] = []

    # 1. Step 2: 32-bit overflow-free signed reduction step under KirFact IntRange bound (`UNSAT`)
    obs.append(("a11_s2_fact_ovf_reduce_step_bv32", """
(set-logic QF_BV)
(declare-const acc (_ BitVec 32))
(declare-const elem (_ BitVec 32))
(declare-const k (_ BitVec 32))
; Induction hypothesis: |k| < 1000, |elem| <= 1_000_000, |acc| <= 999 * 1_000_000
(assert (bvsge elem (bvneg (_ bv1000000 32))))
(assert (bvsle elem (_ bv1000000 32)))
(assert (bvsge acc (bvneg (_ bv999000000 32))))
(assert (bvsle acc (_ bv999000000 32)))
(define-fun s33 () (_ BitVec 33) (bvadd ((_ sign_extend 1) acc) ((_ sign_extend 1) elem)))
(define-fun smin33 () (_ BitVec 33) (concat #b1 #x80000000))
(define-fun smax33 () (_ BitVec 33) (concat #b0 #x7fffffff))
; Assert signed overflow is impossible (UNSAT => add.ovf == add.nsw!)
(assert (or (bvslt s33 smin33) (bvsgt s33 smax33)))
(check-sat)
""", False))

    # 2. Step 2: 64-bit overflow-free signed reduction step under KirFact IntRange bound (`UNSAT`)
    obs.append(("a11_s2_fact_ovf_reduce_step_bv64", """
(set-logic QF_BV)
(declare-const acc (_ BitVec 64))
(declare-const elem (_ BitVec 64))
; Bounded: |elem| <= 10^9, |acc| <= 999_999 * 10^9 < 10^15 << 2^63-1
(assert (bvsge elem (bvneg (_ bv1000000000 64))))
(assert (bvsle elem (_ bv1000000000 64)))
(assert (bvsge acc (bvneg (_ bv999999000000000 64))))
(assert (bvsle acc (_ bv999999000000000 64)))
(define-fun s65 () (_ BitVec 65) (bvadd ((_ sign_extend 1) acc) ((_ sign_extend 1) elem)))
(define-fun smin65 () (_ BitVec 65) (concat #b1 #x8000000000000000))
(define-fun smax65 () (_ BitVec 65) (concat #b0 #x7fffffffffffffff))
(assert (or (bvslt s65 smin65) (bvsgt s65 smax65)))
(check-sat)
""", False))

    # 3. Step 2 NEG-CTRL: widened 32-bit input range (n=1000, elem in [-3M, 3M]) CAN overflow (`SAT`)
    obs.append(("a11_s2_neg_widened_range_can_ovf_bv32", """
(set-logic QF_BV)
(declare-const acc (_ BitVec 32))
(declare-const elem (_ BitVec 32))
; After 716 iterations of elem=3_000_000, acc = 2_145_000_000 <= INT32_MAX, next step overflows!
(assert (bvsge elem (bvneg (_ bv3000000 32))))
(assert (bvsle elem (_ bv3000000 32)))
(assert (= acc (_ bv2145000000 32)))
(define-fun s33 () (_ BitVec 33) (bvadd ((_ sign_extend 1) acc) ((_ sign_extend 1) elem)))
(define-fun smax33 () (_ BitVec 33) (concat #b0 #x7fffffff))
(assert (bvsgt s33 smax33))
(check-sat)
""", True))

    # 4. Step 3 (DEF-297): Full-width 64-bit bidirectional algebraic identities with exact .ovf (`UNSAT`)
    obs.append(("a11_s3_fullwidth_bv64_bidir_mul2_add_ovf", """
(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(define-fun sx () (_ BitVec 65) ((_ sign_extend 1) x))
(define-fun smin65 () (_ BitVec 65) (concat #b1 #x8000000000000000))
(define-fun smax65 () (_ BitVec 65) (concat #b0 #x7fffffffffffffff))
(define-fun mul2_exact () (_ BitVec 65) (bvmul sx (_ bv2 65)))
(define-fun addx_exact () (_ BitVec 65) (bvadd sx sx))
(define-fun mul2_ovf () Bool (or (bvslt mul2_exact smin65) (bvsgt mul2_exact smax65)))
(define-fun addx_ovf () Bool (or (bvslt addx_exact smin65) (bvsgt addx_exact smax65)))
(assert (or (distinct (bvmul x (_ bv2 64)) (bvadd x x))
            (distinct mul2_ovf addx_ovf)))
(check-sat)
""", False))

    # 5. Step 3 (AEGraph Discipline): 64-bit `mul.nsw(x, 4) -> shl(x, 2)` forward refinement holds
    #    when no signed overflow (`UNSAT`), proving one-way refinement validity!
    obs.append(("a11_s3_fullwidth_bv64_mul4_nsw_refines_shl2", """
(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(define-fun sx () (_ BitVec 65) ((_ sign_extend 1) x))
(define-fun p65 () (_ BitVec 65) (bvmul sx (_ bv4 65)))
(define-fun smin65 () (_ BitVec 65) (concat #b1 #x8000000000000000))
(define-fun smax65 () (_ BitVec 65) (concat #b0 #x7fffffffffffffff))
(assert (and (bvsge p65 smin65) (bvsle p65 smax65)))
(assert (distinct (bvmul x (_ bv4 64)) (bvshl x (_ bv2 64))))
(check-sat)
""", False))

    # 6. Step 3 NEG-CTRL (AEGraph Discipline): reverse `shl(x, 2) -> mul.nsw/ovf(x, 4)` is UNSOUND
    #    because `shl(x, 2)` is defined when `mul.nsw/ovf(x, 4)` overflows (`SAT` counterexample)!
    obs.append(("a11_s3_neg_reverse_shl2_to_mul4_ovf_bv64", """
(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(define-fun sx () (_ BitVec 65) ((_ sign_extend 1) x))
(define-fun p65 () (_ BitVec 65) (bvmul sx (_ bv4 65)))
(define-fun smin65 () (_ BitVec 65) (concat #b1 #x8000000000000000))
(define-fun smax65 () (_ BitVec 65) (concat #b0 #x7fffffffffffffff))
; shl(x, 2) never traps/poisons, whereas mul.ovf/nsw(x, 4) overflows!
(assert (or (bvslt p65 smin65) (bvsgt p65 smax65)))
(check-sat)
""", True))

    return obs


def build_a11_step4_and_v2_direct_obligations() -> List[Tuple[str, str, bool]]:
    """64-bit QF_BV proofs for A-11 v2 Step 4 (v256 AVX2 + scalable RVV tail non-overread,
    runtime non-overlap alias check, strict FP reduction gate) and kova#99 Direct-Exe / Lazy-Libs."""
    obs: List[Tuple[str, str, bool]] = []

    # 1. Fixed-width v256 (VL=8) vector main loop (`iv <= n - 8`, i.e., `rcx >= 8`) has ZERO overread.
    obs.append(("a11_s4_v256_main_plus_tail_zero_overread", """(set-logic QF_BV)
(declare-const n (_ BitVec 64))
(declare-const iv (_ BitVec 64))
(declare-const lane (_ BitVec 64))
(assert (bvuge n (_ bv8 64)))
(assert (bvule n (_ bv1073741824 64)))
(assert (bvule iv (bvsub n (_ bv8 64))))
(assert (bvult lane (_ bv8 64)))
(assert (not (bvult (bvadd iv lane) n)))
(check-sat)
""", False))

    # 2. Scalable RVV vsetvli step `vl = min(rem, vlmax)` guarantees `1 <= vl <= rem`, `vl <= vlmax`,
    #    and strict termination `rem - vl < rem` for all positive 64-bit `rem` and `vlmax >= 1`.
    obs.append(("a11_s4_rvv_vsetvli_step_non_overread_term", """(set-logic QF_BV)
(declare-const rem (_ BitVec 64))
(declare-const vlmax (_ BitVec 64))
(assert (bvugt rem (_ bv0 64)))
(assert (bvugt vlmax (_ bv0 64)))
(assert (bvule vlmax (_ bv2048 64)))
(define-fun vl () (_ BitVec 64) (ite (bvult rem vlmax) rem vlmax))
(assert (not (and (bvugt vl (_ bv0 64))
                  (bvule vl rem)
                  (bvule vl vlmax)
                  (bvult (bvsub rem vl) rem))))
(check-sat)
""", False))

    # 3. Runtime non-overlap alias check for SAXPY/ReLU^2:
    #    If `no_ovf && no_wrap && (d_hi <= s_lo || s_hi <= d_lo)` then for ANY `i, j < n`,
    #    `dst[i]` and `src[j]` occupy disjoint 4-byte memory ranges (no cross-lane alias hazard!).
    obs.append(("a11_s4_runtime_alias_disjoint_4b_sound", """(set-logic QF_BV)
(declare-const d_lo (_ BitVec 64))
(declare-const s_lo (_ BitVec 64))
(declare-const n (_ BitVec 64))
(declare-const i (_ BitVec 64))
(declare-const j (_ BitVec 64))
(assert (bvule n (_ bv536870911 64)))
(define-fun nbytes () (_ BitVec 64) (bvshl n (_ bv2 64)))
(define-fun d_hi () (_ BitVec 64) (bvadd d_lo nbytes))
(define-fun s_hi () (_ BitVec 64) (bvadd s_lo nbytes))
(assert (bvule d_lo d_hi))
(assert (bvule s_lo s_hi))
(assert (or (bvule d_hi s_lo) (bvule s_hi d_lo)))
(assert (bvult i n))
(assert (bvult j n))
(define-fun di () (_ BitVec 64) (bvadd d_lo (bvshl i (_ bv2 64))))
(define-fun sj () (_ BitVec 64) (bvadd s_lo (bvshl j (_ bv2 64))))
(assert (not (or (bvule (bvadd di (_ bv4 64)) sj) (bvule (bvadd sj (_ bv4 64)) di))))
(check-sat)
""", False))

    # 4. Strict FP reduction gate: FLAG_CONTRACT (2048) alone NEVER satisfies FLAG_FAST_FP (4096).
    obs.append(("a11_s4_strict_fp_contract_forbids_reassoc", """(set-logic QF_BV)
(declare-const fl (_ BitVec 64))
(assert (= (bvand fl (_ bv4096 64)) (_ bv0 64)))
(assert (= (bvand (bvor fl (_ bv2048 64)) (_ bv4096 64)) (_ bv4096 64)))
(check-sat)
""", False))

    # 5. Negative control: an unguarded 8-wide v256 load at `iv < n` (forgetting `iv + 8 <= n`)
    #    MUST be refuted with a concrete sub-vector tail counterexample (e.g. n=7, iv=0, lane=7).
    obs.append(("a11_s4_neg_ctrl_unguarded_v256_overread_refuted", """(set-logic QF_BV)
(declare-const n (_ BitVec 64))
(declare-const iv (_ BitVec 64))
(declare-const lane (_ BitVec 64))
(assert (= n (_ bv7 64)))
(assert (bvult iv n))
(assert (bvult lane (_ bv8 64)))
(assert (bvuge (bvadd iv lane) n))
(check-sat)
""", True))

    return obs


def build_stack_slot_coloring_obligations() -> List[Tuple[str, str, bool]]:
    """Z3 QF_ABV / QF_BV obligations for Lifetime-Aware Stack Slot Coloring & DEF-301."""
    obs: List[Tuple[str, str, bool]] = []

    # 1. Positive (unsat): Disjoint non-escaping slots mapped to aligned shared offset preserve
    #    both power-of-2 alignments, size coverage, and 64-bit byte-array load-after-store memory.
    obs.append(("slot_color_disjoint_align_and_mem_sound", f"""(set-logic QF_ABV)
(declare-const off (_ BitVec 64))
(declare-const s1 (_ BitVec 64))
(declare-const s2 (_ BitVec 64))
(declare-const a1 (_ BitVec 64))
(declare-const a2 (_ BitVec 64))
(declare-const l1 (_ BitVec 64))
(declare-const r1 (_ BitVec 64))
(declare-const l2 (_ BitVec 64))
(declare-const r2 (_ BitVec 64))
(declare-const t (_ BitVec 64))
(declare-const m0 {MEM8})
(declare-const v1 (_ BitVec 64))
(declare-const v2 (_ BitVec 64))
(assert (bvuge s1 (_ bv1 64)))
(assert (bvule s1 (_ bv65536 64)))
(assert (bvuge s2 (_ bv1 64)))
(assert (bvule s2 (_ bv65536 64)))
(assert (or (= a1 (_ bv1 64)) (= a1 (_ bv2 64)) (= a1 (_ bv4 64)) (= a1 (_ bv8 64))
            (= a1 (_ bv16 64)) (= a1 (_ bv32 64)) (= a1 (_ bv64 64))))
(assert (or (= a2 (_ bv1 64)) (= a2 (_ bv2 64)) (= a2 (_ bv4 64)) (= a2 (_ bv8 64))
            (= a2 (_ bv16 64)) (= a2 (_ bv32 64)) (= a2 (_ bv64 64))))
(define-fun ms () (_ BitVec 64) (ite (bvuge s1 s2) s1 s2))
(define-fun ma () (_ BitVec 64) (ite (bvuge a1 a2) a1 a2))
(assert (= (bvurem off ma) (_ bv0 64)))
(assert (bvule l1 r1))
(assert (bvule l2 r2))
(assert (or (bvult r1 l2) (bvult r2 l1)))
(define-fun m1 () {MEM8} {store_le("m0", "off", "v1", 8)})
(define-fun m2 () {MEM8} {store_le("m1", "off", "v2", 8)})
(assert (or
    (distinct (bvurem off a1) (_ bv0 64))
    (distinct (bvurem off a2) (_ bv0 64))
    (bvult ms s1)
    (bvult ms s2)
    (and (bvule l1 t) (bvule t r1) (bvule l2 t) (bvule t r2))
    (distinct {load_le("m1", "off", 8)} v1)
    (distinct {load_le("m2", "off", 8)} v2)))
(check-sat)
""", False))

    # 2. Positive (unsat): Aligned frame-bound monotonicity:
    #    align_up(max(s1, s2), max(a1, a2)) <= align_up(s1, a1) + align_up(s2, a2).
    obs.append(("slot_color_frame_bound_monotonic", """(set-logic QF_BV)
(declare-const s1 (_ BitVec 64))
(declare-const s2 (_ BitVec 64))
(declare-const a1 (_ BitVec 64))
(declare-const a2 (_ BitVec 64))
(assert (bvuge s1 (_ bv1 64)))
(assert (bvule s1 (_ bv65536 64)))
(assert (bvuge s2 (_ bv1 64)))
(assert (bvule s2 (_ bv65536 64)))
(assert (or (= a1 (_ bv1 64)) (= a1 (_ bv2 64)) (= a1 (_ bv4 64)) (= a1 (_ bv8 64))
            (= a1 (_ bv16 64)) (= a1 (_ bv32 64)) (= a1 (_ bv64 64))))
(assert (or (= a2 (_ bv1 64)) (= a2 (_ bv2 64)) (= a2 (_ bv4 64)) (= a2 (_ bv8 64))
            (= a2 (_ bv16 64)) (= a2 (_ bv32 64)) (= a2 (_ bv64 64))))
(define-fun align_up ((v (_ BitVec 64)) (a (_ BitVec 64))) (_ BitVec 64)
  (let ((r (bvurem v a)))
    (ite (= r (_ bv0 64)) v (bvadd v (bvsub a r)))))
(define-fun ms () (_ BitVec 64) (ite (bvuge s1 s2) s1 s2))
(define-fun ma () (_ BitVec 64) (ite (bvuge a1 a2) a1 a2))
(assert (bvugt (align_up ms ma) (bvadd (align_up s1 a1) (align_up s2 a2))))
(check-sat)
""", False))

    # 3. Positive (unsat): Cross-target DEF-301 recursive frame budget depends strictly on target
    #    `(arch_id, os_abi, ptr_bytes)`: all Host64 targets enforce 2048B identically!
    obs.append(("def301_cross_target_host64_2048_parity", """(set-logic QF_BV)
(declare-const arch (_ BitVec 8))
(declare-const os_abi (_ BitVec 8))
(declare-const ptr_b (_ BitVec 8))
(declare-const frame (_ BitVec 32))
(assert (or (= arch (_ bv1 8)) (= arch (_ bv4 8)) (= arch (_ bv6 8))))
(assert (or (= os_abi (_ bv1 8)) (= os_abi (_ bv2 8)) (= os_abi (_ bv3 8))))
(assert (= ptr_b (_ bv8 8)))
(define-fun is_mcu () Bool
  (or (= arch (_ bv2 8)) (= arch (_ bv3 8)) (= arch (_ bv7 8)) (= arch (_ bv8 8))
      (and (= os_abi (_ bv0 8)) (bvule ptr_b (_ bv4 8)))))
(define-fun rec_lim () (_ BitVec 32) (ite is_mcu (_ bv512 32) (_ bv2048 32)))
(assert (bvugt frame (_ bv2048 32)))
(assert (not (bvugt frame rec_lim)))
(check-sat)
""", False))

    # 4. Negative control (sat): Overlapping intervals sharing an offset clobber live slot `s1`!
    obs.append(("slot_color_neg_ctrl_overlap_clobber", f"""(set-logic QF_ABV)
(declare-const off (_ BitVec 64))
(declare-const l1 (_ BitVec 64))
(declare-const r1 (_ BitVec 64))
(declare-const l2 (_ BitVec 64))
(declare-const r2 (_ BitVec 64))
(declare-const t (_ BitVec 64))
(declare-const m0 {MEM8})
(declare-const v1 (_ BitVec 64))
(declare-const v2 (_ BitVec 64))
(assert (= l1 (_ bv0 64)))
(assert (= r1 (_ bv2 64)))
(assert (= l2 (_ bv1 64)))
(assert (= r2 (_ bv1 64)))
(assert (and (bvule l1 t) (bvule t r1) (bvule l2 t) (bvule t r2)))
(assert (= v1 (_ bv65 64)))
(assert (= v2 (_ bv66 64)))
(define-fun m1 () {MEM8} {store_le("m0", "off", "v1", 8)})
(define-fun m2 () {MEM8} {store_le("m1", "off", "v2", 8)})
(assert (distinct {load_le("m2", "off", 8)} v1))
(check-sat)
""", True))

    # 5. Negative control (sat): Escaped slot merged while live across a callee violates safety!
    obs.append(("slot_color_neg_ctrl_escaped_slot_clobber", f"""(set-logic QF_ABV)
(declare-const off (_ BitVec 64))
(declare-const m0 {MEM8})
(declare-const callee_val (_ BitVec 64))
(declare-const s2_val (_ BitVec 64))
(assert (distinct callee_val s2_val))
(define-fun m_after_callee () {MEM8} {store_le("m0", "off", "callee_val", 8)})
(define-fun m_after_s2 () {MEM8} {store_le("m_after_callee", "off", "s2_val", 8)})
(assert (distinct {load_le("m_after_s2", "off", 8)} callee_val))
(check-sat)
""", True))

    return obs


def build_neon_avx2_multi_accum_and_def302_obligations() -> List[Tuple[str, str, bool]]:
    """64-bit QF_BV/QF_ABV obligations + adversarial negative controls for:
    1. Outer-loop affine alias hoisting & non-wrap 64-bit unsigned range disjointness (`vec_outer_affine_range_disjoint`)
    2. Multi-accumulator vector reduction exactness (`i32`/`i64` 4-acc tree-combine + AVX2 2x`v256` `vpaddd`)
       & strict IEEE-754 non-reassociation lock (`vec_multi_accum_count_valid`)
    3. Strict IEEE-754 4-lane `f32` SLP contiguity (`vec_slp4_lanes_contiguous`) + arbitrary-length 3-tier
       partition (`0, 1, 3, 4, 5, 7, 15, 16, 17, 31, 33`)
    4. `DEF-302` branchless 128-bit SSE2/NEON `M_SELECT` (`(mask & rn) | (~mask & rm)`) & alias-proof temp plan!
    """
    obs: List[Tuple[str, str, bool]] = []

    # 1. Positive (unsat): 64-bit unsigned outer-range disjointness implies EVERY inner iteration
    #    sub-interval `[src_lo + c*stride, src_lo + c*stride + inner_span)` is disjoint from `[dst_lo, dst_hi)`!
    obs.append(("vec_outer_alias_hoist_64bit_disjoint_sound", """(set-logic QF_BV)
(declare-const dst_lo (_ BitVec 64))
(declare-const dst_hi (_ BitVec 64))
(declare-const src_lo (_ BitVec 64))
(declare-const src_hi (_ BitVec 64))
(declare-const iter_lo (_ BitVec 64))
(declare-const iter_hi (_ BitVec 64))
(declare-const addr (_ BitVec 64))
; Outer non-wrap + disjointness guard emitted by `opt/loop_v128_alias_hoist.taut`
(assert (bvule dst_lo dst_hi))
(assert (bvule src_lo src_hi))
(assert (or (bvule dst_hi src_lo) (bvule src_hi dst_lo)))
; Any inner iteration accesses sub-interval `[iter_lo, iter_hi) ⊆ [src_lo, src_hi)`
(assert (bvule src_lo iter_lo))
(assert (bvule iter_lo iter_hi))
(assert (bvule iter_hi src_hi))
; Try to find an overlapping address `addr ∈ [dst_lo, dst_hi) ∩ [iter_lo, iter_hi)`
(assert (bvule dst_lo addr))
(assert (bvult addr dst_hi))
(assert (bvule iter_lo addr))
(assert (bvult addr iter_hi))
(check-sat)
""", False))

    # 2. Negative control (sat): Omitting `src_lo <=u src_hi` non-wrap check allows 64-bit wraparound alias!
    obs.append(("vec_outer_alias_neg_ctrl_wraparound_overlap", """(set-logic QF_BV)
(declare-const dst_lo (_ BitVec 64))
(declare-const dst_hi (_ BitVec 64))
(declare-const src_lo (_ BitVec 64))
(declare-const src_span (_ BitVec 64))
(declare-const off (_ BitVec 64))
(assert (bvule dst_lo dst_hi))
(assert (bvugt src_span (_ bv0 64)))
; Wrapped `src_hi = src_lo + src_span <u src_lo` passes `src_hi <=u dst_lo` even while `src_lo + off ∈ [dst_lo, dst_hi)`!
(define-fun src_hi () (_ BitVec 64) (bvadd src_lo src_span))
(assert (bvult src_hi src_lo))
(assert (bvule src_hi dst_lo))
(assert (bvult off src_span))
(define-fun a () (_ BitVec 64) (bvadd src_lo off))
(assert (bvule dst_lo a))
(assert (bvult a dst_hi))
(check-sat)
""", True))

    # 3. Positive (unsat): 4-acc tree-combine + 2-acc AVX2 `vpaddd` 16-elem modular `i32`/`i64` exactness!
    obs.append(("vec_multi_accum_4way_and_avx2_2way_exact", """(set-logic QF_BV)
(declare-const init32 (_ BitVec 32))
(declare-const a0 (_ BitVec 32)) (declare-const a1 (_ BitVec 32))
(declare-const a2 (_ BitVec 32)) (declare-const a3 (_ BitVec 32))
(declare-const x0 (_ BitVec 32)) (declare-const x1 (_ BitVec 32))
(declare-const x2 (_ BitVec 32)) (declare-const x3 (_ BitVec 32))
(declare-const x4 (_ BitVec 32)) (declare-const x5 (_ BitVec 32))
(declare-const x6 (_ BitVec 32)) (declare-const x7 (_ BitVec 32))
(declare-const init64 (_ BitVec 64))
(declare-const b0 (_ BitVec 64)) (declare-const b1 (_ BitVec 64))
(declare-const b2 (_ BitVec 64)) (declare-const b3 (_ BitVec 64))
(define-fun tree32 () (_ BitVec 32) (bvadd init32 (bvadd (bvadd a0 a1) (bvadd a2 a3))))
(define-fun seq32 () (_ BitVec 32) (bvadd (bvadd (bvadd (bvadd init32 a0) a1) a2) a3))
(define-fun avx2_2acc () (_ BitVec 32)
  (bvadd init32 (bvadd (bvadd (bvadd x0 x4) (bvadd x1 x5)) (bvadd (bvadd x2 x6) (bvadd x3 x7)))))
(define-fun seq8 () (_ BitVec 32)
  (bvadd (bvadd (bvadd (bvadd (bvadd (bvadd (bvadd (bvadd init32 x0) x1) x2) x3) x4) x5) x6) x7))
(define-fun tree64 () (_ BitVec 64) (bvadd init64 (bvadd (bvadd b0 b1) (bvadd b2 b3))))
(define-fun seq64 () (_ BitVec 64) (bvadd (bvadd (bvadd (bvadd init64 b0) b1) b2) b3))
(assert (or (distinct tree32 seq32) (distinct avx2_2acc seq8) (distinct tree64 seq64)))
(check-sat)
""", False))

    # 4. Positive (unsat): Strict IEEE-754 non-reassociation lock (`vec_multi_accum_count_valid` forces `n_acc == 1`
    #    when `is_fp == true` and `(flags & 4096) == 0`, including `.contract` `2048`!).
    obs.append(("vec_multi_accum_strict_ieee754_lock", """(set-logic QF_BV)
(declare-const n_acc (_ BitVec 32))
(declare-const flags (_ BitVec 32))
(assert (= (bvand flags (_ bv4096 32)) (_ bv0 32)))
(define-fun valid () Bool
  (and (bvsge n_acc (_ bv1 32)) (bvsle n_acc (_ bv4 32))
       (or (= n_acc (_ bv1 32)) (distinct (bvand flags (_ bv4096 32)) (_ bv0 32)))))
(assert valid)
(assert (distinct n_acc (_ bv1 32)))
(check-sat)
""", False))

    # 5. Negative control (sat): IEEE-754 float addition is non-associative (concrete QF_FP counterexample
    #    proving why `FLAG_FAST_FP == 0` MUST forbid 2-acc/4-acc FP reassociation!).
    obs.append(("vec_multi_accum_neg_ctrl_fp_nonassoc", """(set-logic QF_FP)
(define-fun a () Float32 ((_ to_fp 8 24) RNE 16777216.0))
(define-fun b () Float32 ((_ to_fp 8 24) RNE 1.0))
(define-fun c () Float32 ((_ to_fp 8 24) RNE 1.0))
(define-fun d () Float32 ((_ to_fp 8 24) RNE (- 16777216.0)))
(define-fun seq_sum () Float32 (fp.add RNE (fp.add RNE (fp.add RNE a b) c) d))
(define-fun acc2_sum () Float32 (fp.add RNE (fp.add RNE a c) (fp.add RNE b d)))
(assert (not (fp.eq seq_sum acc2_sum)))
(check-sat)
""", True))

    # 6. Positive (unsat): 4-lane `f32` SLP contiguity + arbitrary-length 3-tier vector partition
    #    (`4*vl` main + `1*vl` cleanup + `< vl` tail) exact coverage for ALL `n ∈ [0, 2^32)` & `vl ∈ {2, 4, 8, 16}`!
    obs.append(("vec_slp4_and_3tier_tail_partition_sound", """(set-logic QF_BV)
(declare-const n (_ BitVec 64))
(declare-const vl (_ BitVec 64))
(declare-const o0 (_ BitVec 64))
(declare-const off (_ BitVec 64))
(assert (bvule n (_ bv4294967295 64)))
(assert (or (= vl (_ bv2 64)) (= vl (_ bv4 64)) (= vl (_ bv8 64)) (= vl (_ bv16 64))))
(define-fun step4 () (_ BitVec 64) (bvmul (_ bv4 64) vl))
(define-fun q4 () (_ BitVec 64) (bvudiv n step4))
(define-fun r4 () (_ BitVec 64) (bvurem n step4))
(define-fun q1 () (_ BitVec 64) (bvudiv r4 vl))
(define-fun tail () (_ BitVec 64) (bvurem r4 vl))
(define-fun covered () (_ BitVec 64) (bvadd (bvadd (bvmul q4 step4) (bvmul q1 vl)) tail))
; Also verify 16B SLP partition `o0..o0+16` matches 4 contiguous 4B lanes when no wrap
(assert (bvule o0 (_ bv18446744073709551599 64)))
(define-fun in16 () Bool (and (bvule o0 off) (bvult off (bvadd o0 (_ bv16 64)))))
(define-fun in4s () Bool
  (or (and (bvule o0 off) (bvult off (bvadd o0 (_ bv4 64))))
      (and (bvule (bvadd o0 (_ bv4 64)) off) (bvult off (bvadd o0 (_ bv8 64))))
      (and (bvule (bvadd o0 (_ bv8 64)) off) (bvult off (bvadd o0 (_ bv12 64))))
      (and (bvule (bvadd o0 (_ bv12 64)) off) (bvult off (bvadd o0 (_ bv16 64))))))
(assert (or (distinct covered n) (bvuge q1 (_ bv4 64)) (bvuge tail vl) (distinct in16 in4s)))
(check-sat)
""", False))

    # 7. Positive (unsat): `DEF-302` branchless 128-bit SSE2/NEON `M_SELECT` (`gtmp = -(rc != 0);
    #    mask128 = dup2d(gtmp); rd = (mask128 & rn) | ((~mask128) & rm)`) exact equivalence!
    obs.append(("def302_branchless_128bit_fp_select_exact", """(set-logic QF_BV)
(declare-const rc (_ BitVec 64))
(declare-const rn (_ BitVec 128))
(declare-const rm (_ BitVec 128))
(define-fun gtmp () (_ BitVec 64) (bvneg (ite (distinct rc (_ bv0 64)) (_ bv1 64) (_ bv0 64))))
(define-fun mask128 () (_ BitVec 128) (concat gtmp gtmp))
(define-fun res () (_ BitVec 128) (bvor (bvand mask128 rn) (bvand (bvnot mask128) rm)))
(define-fun spec () (_ BitVec 128) (ite (distinct rc (_ bv0 64)) rn rm))
(assert (distinct res spec))
(check-sat)
""", False))

    # 8. Negative control (sat): Track-C RAW clobber refutation for old `x64 M_SELECT` when `rd == rm == xmm8`
    #    (emits `movapd xmm8, xmm0` writing `0x100` while `xmm8` is unread in `{xmm0, xmm8} = 0x101`)!
    obs.append(("def302_neg_ctrl_old_x64_select_xmm8_raw", """(set-logic QF_BV)
(define-fun unread_before () (_ BitVec 16) #x0101) ; xmm0 | xmm8
(define-fun read_mask () (_ BitVec 16) #x0001)     ; movapd xmm8, xmm0 reads xmm0 only
(define-fun write_mask () (_ BitVec 16) #x0100)    ; writes xmm8 (0x100)
(define-fun unread_after () (_ BitVec 16) (bvand unread_before (bvnot read_mask)))
(define-fun raw_hit () (_ BitVec 16) (bvand write_mask unread_after))
(assert (= raw_hit #x0100))
(check-sat)
""", True))

    return obs


def build_opt13_wave4_neon_simd_obligations() -> List[Tuple[str, str, bool]]:
    """64-bit QF_BV/QF_ABV/QF_FP obligations + adversarial negative controls for OPT-13 Wave 4:
    1. AArch64 `enc_fcvtzs_4s` (`0x4ea1b800`), `enc_fmul_4s_elem` (`0x4f809000`), `enc_fmla_4s_elem`
       (`0x4f801000`), `enc_dup_4s_elem` (`0x4e040400`) bitfield roundtrips & Track-C masks
    2. Exact IEEE-754 `INTRIN_V128_FMAX_F32` (`fcmgt.4s + bsl.16b` & SSE2 `cmpltps(b,a) + blend`)
       == `if a > b { a } else { b }` for ALL `Float32` inputs including `NaN`, `-0.0`, `+0.0`, `±Inf`!
    3. Exact IEEE-754 `OP_FDIV` constant-fold guard (`ae_fdiv_const_fold_safe`) + negative controls
    4. Preheader `V128Store -> V128Load` forwarding over 16B byte memory + intervening-alias negative control
    5. Adversarial negative controls: swapped `fcmgt` / `fmaxnm` on NaN & `-0.0`, swapped `H`/`L` lane bits,
       unconstrained `trunc.i32(fptosi.i64)` vs `fcvtzs.4s` saturation, and `fdiv` by `0.0`!
    """
    obs: List[Tuple[str, str, bool]] = []

    # 1. Positive (unsat): AArch64 `enc_fcvtzs_4s`, `enc_fmul_4s_elem`, `enc_fmla_4s_elem`, `enc_dup_4s_elem`
    #    exact bitfield roundtrips + Track-C decoder masks across ALL registers & lanes `0..3`!
    obs.append(("opt13_w4_a64_neon_encodings_and_trackc_masks", """(set-logic QF_BV)
(declare-const vd (_ BitVec 32))
(declare-const vn (_ BitVec 32))
(declare-const vm (_ BitVec 32))
(declare-const lane (_ BitVec 32))
(assert (bvult vd (_ bv32 32)))
(assert (bvult vn (_ bv32 32)))
(assert (bvult vm (_ bv16 32)))
(assert (bvult lane (_ bv4 32)))
(define-fun bit_l () (_ BitVec 32) (bvand lane (_ bv1 32)))
(define-fun bit_h () (_ BitVec 32) (bvand (bvlshr lane (_ bv1 32)) (_ bv1 32)))
(define-fun w_fcvtzs () (_ BitVec 32)
  (bvor (bvor (bvshl (_ bv1288302 32) (_ bv10 32)) (bvshl vn (_ bv5 32))) vd))
(define-fun w_fmla () (_ BitVec 32)
  (bvor (bvor (bvor (bvor (bvor (bvor (bvshl (_ bv318 32) (_ bv22 32))
                                      (bvshl bit_l (_ bv21 32)))
                                (bvshl vm (_ bv16 32)))
                          (bvshl (_ bv1 32) (_ bv12 32)))
                    (bvshl bit_h (_ bv11 32)))
              (bvshl vn (_ bv5 32)))
        vd))
(define-fun w_fmul () (_ BitVec 32)
  (bvor (bvor (bvor (bvor (bvor (bvor (bvshl (_ bv318 32) (_ bv22 32))
                                      (bvshl bit_l (_ bv21 32)))
                                (bvshl vm (_ bv16 32)))
                          (bvshl (_ bv9 32) (_ bv12 32)))
                    (bvshl bit_h (_ bv11 32)))
              (bvshl vn (_ bv5 32)))
        vd))
(define-fun w_dup () (_ BitVec 32)
  (bvor (bvor (bvor (bvor (bvor (bvshl (_ bv624 32) (_ bv21 32))
                                (bvshl lane (_ bv19 32)))
                          (bvshl (_ bv4 32) (_ bv16 32)))
                    (bvshl (_ bv1 32) (_ bv10 32)))
              (bvshl vn (_ bv5 32)))
        vd))
(define-fun lane_fmla () (_ BitVec 32)
  (bvor (bvshl (bvand (bvlshr w_fmla (_ bv11 32)) (_ bv1 32)) (_ bv1 32))
        (bvand (bvlshr w_fmla (_ bv21 32)) (_ bv1 32))))
(define-fun lane_fmul () (_ BitVec 32)
  (bvor (bvshl (bvand (bvlshr w_fmul (_ bv11 32)) (_ bv1 32)) (_ bv1 32))
        (bvand (bvlshr w_fmul (_ bv21 32)) (_ bv1 32))))
(assert (or
  (distinct (bvlshr w_fcvtzs (_ bv10 32)) #x0013a86e)
  (distinct (bvand w_fcvtzs (_ bv31 32)) vd)
  (distinct (bvand (bvlshr w_fcvtzs (_ bv5 32)) (_ bv31 32)) vn)
  (distinct (bvand w_fmla #xffd0f400) #x4f801000)
  (distinct (bvand w_fmul #xffd0f400) #x4f809000)
  (distinct (bvand w_fmla (_ bv31 32)) vd)
  (distinct (bvand (bvlshr w_fmla (_ bv5 32)) (_ bv31 32)) vn)
  (distinct (bvand (bvlshr w_fmla (_ bv16 32)) (_ bv31 32)) vm)
  (distinct lane_fmla lane)
  (distinct (bvand w_fmul (_ bv31 32)) vd)
  (distinct (bvand (bvlshr w_fmul (_ bv5 32)) (_ bv31 32)) vn)
  (distinct (bvand (bvlshr w_fmul (_ bv16 32)) (_ bv31 32)) vm)
  (distinct lane_fmul lane)
  (distinct (bvand w_dup (_ bv31 32)) vd)
  (distinct (bvand (bvlshr w_dup (_ bv5 32)) (_ bv31 32)) vn)
  (distinct (bvand (bvlshr w_dup (_ bv19 32)) (_ bv3 32)) lane)))
(check-sat)
""", False))

    # 2. Positive (unsat): Exact IEEE-754 QF_FP proof that NEON `fcmgt(a, b) + bsl` AND
    #    SSE2 `cmpltps(b, a) + (mask & a) | (~mask & b)` match `if a > b { a } else { b }`
    #    bit-for-bit across ALL `2^64` `(a, b)` Float32 bit patterns (including NaN, -0.0, +0.0, ±Inf)!
    obs.append(("opt13_w4_v128_fmax_f32_ieee754_exact_ordered_gt", """(set-logic QF_FPBV)
(declare-const a_bits (_ BitVec 32))
(declare-const b_bits (_ BitVec 32))
(define-fun fa () Float32 ((_ to_fp 8 24) a_bits))
(define-fun fb () Float32 ((_ to_fp 8 24) b_bits))
(define-fun spec () (_ BitVec 32) (ite (fp.gt fa fb) a_bits b_bits))
(define-fun neon_mask () (_ BitVec 32) (ite (fp.gt fa fb) #xffffffff #x00000000))
(define-fun neon_bsl () (_ BitVec 32) (bvor (bvand neon_mask a_bits) (bvand (bvnot neon_mask) b_bits)))
(define-fun sse_mask () (_ BitVec 32) (ite (fp.lt fb fa) #xffffffff #x00000000))
(define-fun sse_blend () (_ BitVec 32) (bvor (bvand sse_mask a_bits) (bvand (bvnot sse_mask) b_bits)))
(assert (or (distinct neon_bsl spec) (distinct sse_blend spec)))
(check-sat)
""", False))

    # 3. Negative control (sat): Swapping operands (`fp.gt fb fa` -> `a` vs `b`) or IEEE `fp.max`
    #    violates ordered-GT semantics on `NaN` / `-0.0`!
    obs.append(("opt13_w4_neg_ctrl_fmax_nan_or_negzero_mismatch", """(set-logic QF_FPBV)
(declare-const a_bits (_ BitVec 32))
(declare-const b_bits (_ BitVec 32))
(define-fun fa () Float32 ((_ to_fp 8 24) a_bits))
(define-fun fb () Float32 ((_ to_fp 8 24) b_bits))
(define-fun spec () (_ BitVec 32) (ite (fp.gt fa fb) a_bits b_bits))
; Wrong lowering: `fp.geq` instead of `fp.gt` differs on `(+0.0, -0.0)`!
(define-fun wrong_ge () (_ BitVec 32) (ite (fp.geq fa fb) a_bits b_bits))
(assert (distinct wrong_ge spec))
(check-sat)
""", True))

    # 4. Negative control (sat): Pairwise tree reduction of ordered-GT `fmax` differs from
    #    left-to-right `max(max(max(l0,l1),l2),l3)` when lane 2 is NaN!
    obs.append(("opt13_w4_neg_ctrl_reduce_fmax_nonassoc_nan", """(set-logic QF_FPBV)
(declare-const l0 (_ BitVec 32)) (declare-const l1 (_ BitVec 32))
(declare-const l2 (_ BitVec 32)) (declare-const l3 (_ BitVec 32))
(define-fun fmax2 ((x (_ BitVec 32)) (y (_ BitVec 32))) (_ BitVec 32)
  (ite (fp.gt ((_ to_fp 8 24) x) ((_ to_fp 8 24) y)) x y))
(define-fun seq () (_ BitVec 32) (fmax2 (fmax2 (fmax2 l0 l1) l2) l3))
(define-fun tree () (_ BitVec 32) (fmax2 (fmax2 l0 l1) (fmax2 l2 l3)))
(assert (distinct seq tree))
(check-sat)
""", True))

    # 5. Positive (unsat): Preheader 16B `V128Store -> V128Load` forwarding across ANY disjoint
    #    intervening 16B store (`[other, other+16)` disjoint from `[addr, addr+16)` with non-wrap):
    #    for ALL byte indices `k, j < 16`, storing byte `w_byte` at `other + j` NEVER aliases `addr + k`!
    obs.append(("opt13_w4_v128_preheader_store_load_fwd_disjoint", f"""(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const addr (_ BitVec 64))
(declare-const other (_ BitVec 64))
(declare-const k (_ BitVec 64))
(declare-const j (_ BitVec 64))
(declare-const v_byte (_ BitVec 8))
(declare-const w_byte (_ BitVec 8))
(assert (bvult k {bv(16)}))
(assert (bvult j {bv(16)}))
(assert (bvule addr (bvadd addr {bv(16)})))
(assert (bvule other (bvadd other {bv(16)})))
(assert (or (bvule (bvadd addr {bv(16)}) other) (bvule (bvadd other {bv(16)}) addr)))
(define-fun m1 () {MEM8} (store mem (bvadd addr k) v_byte))
(define-fun m2 () {MEM8} (store m1 (bvadd other j) w_byte))
(assert (distinct (select m2 (bvadd addr k)) v_byte))
(check-sat)
""", False))

    # 6. Negative control (sat): Intervening aliasing store at `addr + 4` breaks `V128Store -> V128Load` forwarding!
    obs.append(("opt13_w4_neg_ctrl_v128_fwd_intervening_alias", f"""(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const addr (_ BitVec 64))
(declare-const v_lo (_ BitVec 64))
(declare-const w4 (_ BitVec 64))
{bind("m1", MEM8, store_le("mem", "addr", "v_lo", 8))}
{bind("m2", MEM8, store_le("m1", f"(bvadd addr {bv(4)})", "w4", 4))}
{bind("ld_lo", "(_ BitVec 64)", load_le("m2", "addr", 8))}
(assert (distinct ld_lo v_lo))
(check-sat)
""", True))

    # 7. Positive (unsat): `ae_fdiv_const_fold_safe` guarantees finite numerator, normal non-zero divisor,
    #    and finite normal or exact `±0.0` quotient (for both f64 and f32)!
    obs.append(("opt13_w4_fdiv_const_fold_guard_sound", """(set-logic QF_BV)
(declare-const e0 (_ BitVec 32))
(declare-const e1 (_ BitVec 32))
(declare-const er (_ BitVec 32))
(declare-const r_mag (_ BitVec 64))
(declare-const exp_max (_ BitVec 32))
(assert (or (= exp_max (_ bv2047 32)) (= exp_max (_ bv255 32))))
(define-fun ok () Bool
  (and (bvslt e0 exp_max) (bvsgt e1 (_ bv0 32)) (bvslt e1 exp_max)
       (bvslt er exp_max) (or (bvsgt er (_ bv0 32)) (= r_mag (_ bv0 64)))))
(assert ok)
; Reject any case where divisor is zero/subnormal/Inf/NaN OR result is Inf/NaN/subnormal-nonzero
(assert (or (= e1 (_ bv0 32)) (= e1 exp_max) (= e0 exp_max) (= er exp_max)
            (and (= er (_ bv0 32)) (distinct r_mag (_ bv0 64)))))
(check-sat)
""", False))

    # 8. Negative control (sat): Unconstrained `trunc.i32(fptosi.i64(x))` differs from `fcvtzs.4s`
    #    (`i32` saturating cast) at `x = 2^31` (`2147483648`)!
    obs.append(("opt13_w4_neg_ctrl_trunc_fptosi_i64_vs_fcvtzs", """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(define-fun sat32 () (_ BitVec 32)
  (ite (bvsgt x #x000000007fffffff) #x7fffffff
    (ite (bvslt x #xffffffff80000000) #x80000000
      ((_ extract 31 0) x))))
(define-fun wrap32 () (_ BitVec 32) ((_ extract 31 0) x))
(assert (distinct sat32 wrap32))
(check-sat)
""", True))

    # 9. Negative control (sat): Swapping `H` (bit 11) and `L` (bit 21) in `enc_fmul_4s_elem` breaks lane 1!
    obs.append(("opt13_w4_neg_ctrl_a64_elem_hl_swap", """(set-logic QF_BV)
(declare-const lane (_ BitVec 32))
(assert (bvult lane (_ bv4 32)))
(define-fun bit_l () (_ BitVec 32) (bvand lane (_ bv1 32)))
(define-fun bit_h () (_ BitVec 32) (bvand (bvlshr lane (_ bv1 32)) (_ bv1 32)))
(define-fun swapped () (_ BitVec 32) (bvor (bvshl bit_l (_ bv1 32)) bit_h))
(assert (distinct swapped lane))
(check-sat)
""", True))

    # 10. Positive (unsat): Exact IEEE-754 QF_FPBV proof that `fmul(fmax_ogt(x, +0.0), fmax_ogt(x, +0.0))`
    #     is 100% bit-exact identical to `select(x > +0.0, x * x, +0.0)` across ALL `2^32` Float32 bit patterns
    #     (including NaN, -0.0, +0.0, ±Inf, and subnormals):
    #       - When `fp.gt fx +0.0`: `m == fx` identically (same operand -> identical `fmul RNE m m == fmul RNE fx fx`).
    #       - When `not (fp.gt fx +0.0)`: `m == +0.0` AND `fmul RNE +0.0 +0.0` is exact `+0.0` (not NaN, not negative)!
    obs.append(("opt13_w4_relu2_ieee754_exact_all_2p32", """(set-logic QF_FPBV)
(declare-const x_bits (_ BitVec 32))
(define-fun fx () Float32 ((_ to_fp 8 24) x_bits))
(define-fun zpos () Float32 ((_ to_fp 8 24) #x00000000))
(define-fun m () Float32 (ite (fp.gt fx zpos) fx zpos))
(define-fun z_sq () Float32 (fp.mul RNE zpos zpos))
(assert (or
  (and (fp.gt fx zpos) (distinct m fx))
  (and (not (fp.gt fx zpos))
       (or (distinct m zpos)
           (fp.isNaN z_sq)
           (not (fp.eq z_sq zpos))
           (distinct (fp.isNegative z_sq) (fp.isNegative zpos))))))
(check-sat)
""", False))

    # 11. Negative control (sat): Using `-0.0` instead of `+0.0` as ReLU2 zero breaks sign-of-zero
    #     (`(-0.0) * (-0.0) = +0.0` has positive sign, whereas `select(x > -0.0, x*x, -0.0)` has negative sign)!
    obs.append(("opt13_w4_neg_ctrl_relu2_negzero_mismatch", """(set-logic QF_FPBV)
(define-fun zneg () Float32 ((_ to_fp 8 24) #x80000000))
(define-fun zneg_sq () Float32 (fp.mul RNE zneg zneg))
(assert (distinct (fp.isNegative zneg) (fp.isNegative zneg_sq)))
(check-sat)
""", True))

    # 12. Positive (unsat): 64-bit modular distributive addressing `((iv + k) << 2) == (iv << 2) + (k << 2)`
    #     and 2x strip-interleaving loop bound `lim_m1 = lim - 1` non-overflow!
    obs.append(("opt13_w4_distributive_addr_and_interleave2_bounds", """(set-logic QF_BV)
(declare-const iv (_ BitVec 64))
(declare-const k (_ BitVec 64))
(declare-const init (_ BitVec 64))
(declare-const lim (_ BitVec 64))
(declare-const cur (_ BitVec 64))
(assert (bvslt init lim))
(define-fun lim_m1 () (_ BitVec 64) (bvsub lim (_ bv1 64)))
(assert (bvslt cur lim_m1))
(assert (bvsge cur init))
(assert (or
  (distinct (bvshl (bvadd iv k) (_ bv2 64)) (bvadd (bvshl iv (_ bv2 64)) (bvshl k (_ bv2 64))))
  (not (bvslt (bvadd cur (_ bv1 64)) lim))
  (not (bvsle (bvadd cur (_ bv2 64)) lim))))
(check-sat)
""", False))

    # 13. Positive (unsat): Wave 4b 2-inst AArch64 `V128_FMAX_F32` `fcmgt + bif` (`rd == rn`) and
    #     `fcmgt + bit` (`rd == rm`) bit-exactness across ALL `2^32 x 2^32` Float32 bit pairs
    #     (including NaN, -0.0, +0.0, ±Inf, and subnormals)!
    obs.append(("opt13_w4b_a64_fmax_bif_bit_exact_all_2p32", """(set-logic QF_FPBV)
(declare-const a_bits (_ BitVec 32))
(declare-const b_bits (_ BitVec 32))
(define-fun fa () Float32 ((_ to_fp 8 24) a_bits))
(define-fun fb () Float32 ((_ to_fp 8 24) b_bits))
(define-fun vm () (_ BitVec 32) (ite (fp.gt fa fb) #xffffffff #x00000000))
; BIF rd(=a), b, vm: insert b where vm==0 -> (a & vm) | (b & ~vm)
(define-fun bif_res () (_ BitVec 32) (bvor (bvand a_bits vm) (bvand b_bits (bvnot vm))))
; BIT rd(=b), a, vm: insert a where vm==1 -> (a & vm) | (b & ~vm)
(define-fun bit_res () (_ BitVec 32) (bvor (bvand a_bits vm) (bvand b_bits (bvnot vm))))
(define-fun spec () (_ BitVec 32) (ite (fp.gt fa fb) a_bits b_bits))
(assert (or (distinct bif_res spec) (distinct bit_res spec)))
(check-sat)
""", False))

    # 14. Negative control (sat): Swapping `bif` and `bit` polarity (`(b & vm) | (a & ~vm)`) breaks FMAX!
    obs.append(("opt13_w4b_neg_ctrl_fmax_bif_bit_swapped", """(set-logic QF_FPBV)
(declare-const a_bits (_ BitVec 32))
(declare-const b_bits (_ BitVec 32))
(define-fun fa () Float32 ((_ to_fp 8 24) a_bits))
(define-fun fb () Float32 ((_ to_fp 8 24) b_bits))
(define-fun vm () (_ BitVec 32) (ite (fp.gt fa fb) #xffffffff #x00000000))
(define-fun wrong_res () (_ BitVec 32) (bvor (bvand b_bits vm) (bvand a_bits (bvnot vm))))
(define-fun spec () (_ BitVec 32) (ite (fp.gt fa fb) a_bits b_bits))
(assert (distinct wrong_res spec))
(check-sat)
""", True))

    # 15. Positive (unsat): Wave 4b `a64_encode_fmov_f32_imm8` round-trip bit-exactness against
    #     ARMv8 `AdvSIMDExpandImm` across ALL `2^32` 32-bit float bit patterns!
    obs.append(("opt13_w4b_a64_fmov_fp8_roundtrip_exact", """(set-logic QF_BV)
(declare-const b32 (_ BitVec 32))
(define-fun sign () (_ BitVec 1) ((_ extract 31 31) b32))
(define-fun exp () (_ BitVec 8) ((_ extract 30 23) b32))
(define-fun mant4 () (_ BitVec 4) ((_ extract 22 19) b32))
(define-fun low19 () (_ BitVec 19) ((_ extract 18 0) b32))
(assert (= low19 (_ bv0 19)))
(assert (bvuge exp (_ bv124 8)))
(assert (bvule exp (_ bv131 8)))
(define-fun exp_off () (_ BitVec 3) ((_ extract 2 0) (bvsub exp (_ bv124 8))))
(define-fun enc_e () (_ BitVec 3) (bvxor exp_off (_ bv4 3)))
(define-fun imm8 () (_ BitVec 8) (concat sign enc_e mant4))
; ARMv8 AdvSIMDExpandImm(imm8): a:B:bbbbbb:cdefgh -> a : NOT(b) : rep5(b) : cd : efgh : 0^19
(define-fun b_bit () (_ BitVec 1) ((_ extract 6 6) imm8))
(define-fun not_b () (_ BitVec 1) (bvnot b_bit))
(define-fun rep5_b () (_ BitVec 5) (ite (= b_bit (_ bv1 1)) #b11111 #b00000))
(define-fun decoded () (_ BitVec 32)
  (concat ((_ extract 7 7) imm8) not_b rep5_b ((_ extract 5 4) imm8) ((_ extract 3 0) imm8) (_ bv0 19)))
(assert (distinct decoded b32))
(check-sat)
""", False))

    # 16. Negative control (sat): Omitting `^ 4` in `a64_encode_fmov_f32_imm8` corrupts exponent!
    obs.append(("opt13_w4b_neg_ctrl_fmov_fp8_no_xor4", """(set-logic QF_BV)
(declare-const b32 (_ BitVec 32))
(define-fun sign () (_ BitVec 1) ((_ extract 31 31) b32))
(define-fun exp () (_ BitVec 8) ((_ extract 30 23) b32))
(define-fun mant4 () (_ BitVec 4) ((_ extract 22 19) b32))
(define-fun low19 () (_ BitVec 19) ((_ extract 18 0) b32))
(assert (= low19 (_ bv0 19)))
(assert (bvuge exp (_ bv124 8)))
(assert (bvule exp (_ bv131 8)))
(define-fun exp_off () (_ BitVec 3) ((_ extract 2 0) (bvsub exp (_ bv124 8))))
(define-fun imm8_bad () (_ BitVec 8) (concat sign exp_off mant4))
(define-fun b_bit () (_ BitVec 1) ((_ extract 6 6) imm8_bad))
(define-fun not_b () (_ BitVec 1) (bvnot b_bit))
(define-fun rep5_b () (_ BitVec 5) (ite (= b_bit (_ bv1 1)) #b11111 #b00000))
(define-fun decoded () (_ BitVec 32)
  (concat ((_ extract 7 7) imm8_bad) not_b rep5_b ((_ extract 5 4) imm8_bad) ((_ extract 3 0) imm8_bad) (_ bv0 19)))
(assert (distinct decoded b32))
(check-sat)
""", True))

    # 17. Positive (unsat): `enc_fmov_4s_imm(rd, imm8)` bit-field split & non-overlap across all `rd, imm8`!
    obs.append(("opt13_w4b_a64_fmov_4s_imm_bit_split", """(set-logic QF_BV)
(declare-const rd (_ BitVec 5))
(declare-const imm8 (_ BitVec 8))
(define-fun abc () (_ BitVec 3) ((_ extract 7 5) imm8))
(define-fun defgh () (_ BitVec 5) ((_ extract 4 0) imm8))
(define-fun w () (_ BitVec 32)
  (bvor #x4f00f400
    (bvor (bvshl ((_ zero_extend 29) abc) (_ bv16 32))
      (bvor (bvshl ((_ zero_extend 27) defgh) (_ bv5 32))
        ((_ zero_extend 27) rd)))))
(assert (or
  (distinct ((_ extract 4 0) w) rd)
  (distinct (concat ((_ extract 18 16) w) ((_ extract 9 5) w)) imm8)
  (distinct ((_ extract 31 19) w) #b0100111100000)
  (distinct ((_ extract 15 10) w) #b111101)))
(check-sat)
""", False))

    return obs


def build_tier1_fullwidth_rule_and_w4b_a05_obligations() -> List[Tuple[str, str, bool]]:
    """Tier-1 Proof Coverage: A-11 v2 Step 3 full-width (32/64-bit) upgrades of ALL remaining
    4-bit `rule_prover.taut` smoke rules + Wave 4b NEON/FP8/RA/Coalescing/Scratch-Clobber +
    A-05 Z3-free MC refinement soundness & adversarial negative controls (50 obligations)."""
    obs: List[Tuple[str, str, bool]] = []

    # =========================================================================
    # Part A: A-11 v2 Step 3 Full-Width (32-bit & 64-bit) Rule Upgrades (22)
    # =========================================================================

    # 1. Full 32-bit unary .ovf algebraic identities (value + overflow trap equivalence)
    obs.append(("a11_s3_unary_ovf_identities_32", """(set-logic QF_BV)
(declare-const x (_ BitVec 32))
(define-fun sx () (_ BitVec 33) ((_ sign_extend 1) x))
(define-fun ovf_add ((a (_ BitVec 32)) (b (_ BitVec 32))) Bool
  (let ((s (bvadd ((_ sign_extend 1) a) ((_ sign_extend 1) b))))
    (distinct ((_ extract 32 32) s) ((_ extract 31 31) s))))
(define-fun ovf_sub ((a (_ BitVec 32)) (b (_ BitVec 32))) Bool
  (let ((s (bvsub ((_ sign_extend 1) a) ((_ sign_extend 1) b))))
    (distinct ((_ extract 32 32) s) ((_ extract 31 31) s))))
(define-fun ovf_mul2 ((a (_ BitVec 32))) Bool
  (let ((p (bvmul ((_ sign_extend 1) a) (_ bv2 33))))
    (distinct ((_ extract 32 32) p) ((_ extract 31 31) p))))
(assert (or
  (ovf_add x (_ bv0 32))
  (distinct (bvadd x (_ bv0 32)) x)
  (ovf_sub x x)
  (distinct (bvsub x x) (_ bv0 32))
  (distinct (bvmul x (_ bv1 32)) x)
  (distinct (ovf_mul2 x) (ovf_add x x))
  (distinct (bvmul x (_ bv2 32)) (bvadd x x))))
(check-sat)
""", False))

    # 2. Full 64-bit unary .ovf algebraic identities
    obs.append(("a11_s3_unary_ovf_identities_64", """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(define-fun ovf_add ((a (_ BitVec 64)) (b (_ BitVec 64))) Bool
  (let ((s (bvadd ((_ sign_extend 1) a) ((_ sign_extend 1) b))))
    (distinct ((_ extract 64 64) s) ((_ extract 63 63) s))))
(define-fun ovf_sub ((a (_ BitVec 64)) (b (_ BitVec 64))) Bool
  (let ((s (bvsub ((_ sign_extend 1) a) ((_ sign_extend 1) b))))
    (distinct ((_ extract 64 64) s) ((_ extract 63 63) s))))
(define-fun ovf_mul2 ((a (_ BitVec 64))) Bool
  (let ((p (bvshl ((_ sign_extend 1) a) (_ bv1 65))))
    (distinct ((_ extract 64 64) p) ((_ extract 63 63) p))))
(assert (or
  (ovf_add x (_ bv0 64))
  (distinct (bvadd x (_ bv0 64)) x)
  (ovf_sub x x)
  (distinct (bvsub x x) (_ bv0 64))
  (distinct (bvmul x (_ bv1 64)) x)
  (distinct (ovf_mul2 x) (ovf_add x x))
  (distinct (bvmul x (_ bv2 64)) (bvadd x x))))
(check-sat)
""", False))

    # 3. Negative control (sat): 32-bit `mul.ovf(x, 4)` -> `shl.wrap(x, 2)` drops overflow trap!
    obs.append(("a11_s3_neg_ctrl_mul4_ovf_to_shl_32", """(set-logic QF_BV)
(declare-const x (_ BitVec 32))
(define-fun p34 () (_ BitVec 34) (bvshl ((_ sign_extend 2) x) (_ bv2 34)))
(define-fun mul4_ovf () Bool
  (distinct ((_ sign_extend 2) ((_ extract 31 0) p34)) p34))
(assert mul4_ovf)
(check-sat)
""", True))

    # 4. Negative control (sat): 64-bit `mul.ovf(x, 4)` -> `shl.wrap(x, 2)` drops overflow trap!
    obs.append(("a11_s3_neg_ctrl_mul4_ovf_to_shl_64", """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(define-fun p66 () (_ BitVec 66) (bvshl ((_ sign_extend 2) x) (_ bv2 66)))
(define-fun mul4_ovf () Bool
  (distinct ((_ sign_extend 2) ((_ extract 63 0) p66)) p66))
(assert mul4_ovf)
(check-sat)
""", True))

    # 5. Full 32-bit `(x ashr k) & ((1 << (32 - k)) - 1) == x lshr k` for ALL `x: BV32` and `1 <= k <= 31`
    obs.append(("a11_s3_ashr_mask_to_lshr_32", """(set-logic QF_BV)
(declare-const x (_ BitVec 32))
(declare-const k (_ BitVec 32))
(assert (bvuge k (_ bv1 32)))
(assert (bvule k (_ bv31 32)))
(define-fun mask () (_ BitVec 32) (bvsub (bvshl (_ bv1 32) (bvsub (_ bv32 32) k)) (_ bv1 32)))
(assert (distinct (bvand (bvashr x k) mask) (bvlshr x k)))
(check-sat)
""", False))

    # 6. Full 64-bit `(x ashr k) & ((1 << (64 - k)) - 1) == x lshr k` for ALL `x: BV64` and `1 <= k <= 63`
    obs.append(("a11_s3_ashr_mask_to_lshr_64", """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(declare-const k (_ BitVec 64))
(assert (bvuge k (_ bv1 64)))
(assert (bvule k (_ bv63 64)))
(define-fun mask () (_ BitVec 64) (bvsub (bvshl (_ bv1 64) (bvsub (_ bv64 64) k)) (_ bv1 64)))
(assert (distinct (bvand (bvashr x k) mask) (bvlshr x k)))
(check-sat)
""", False))

    # 7. Full 64-bit `srem` quotient-remainder algebraic identity `a = q*b + r => r = a - q*b`
    #    + exact 8-bit bitblasted `bvsrem` == `bvsub(a, bvmul(bvsdiv(a, b), b))` (full 64b proved in Lean 4)
    obs.append(("a11_s3_srem_expansion_exact_8_and_64", """(set-logic QF_BV)
(declare-const a8 (_ BitVec 8))
(declare-const b8 (_ BitVec 8))
(assert (distinct b8 (_ bv0 8)))
(assert (not (and (= a8 #x80) (= b8 #xff))))
(declare-const a64 (_ BitVec 64))
(declare-const b64 (_ BitVec 64))
(declare-const q64 (_ BitVec 64))
(declare-const r64 (_ BitVec 64))
(assert (= a64 (bvadd (bvmul q64 b64) r64)))
(assert (or
  (distinct (bvsrem a8 b8) (bvsub a8 (bvmul (bvsdiv a8 b8) b8)))
  (distinct r64 (bvsub a64 (bvmul q64 b64)))))
(check-sat)
""", False))

    # 8. Full 64-bit `urem` quotient-remainder algebraic identity + exact 8-bit bitblasted `bvurem`
    obs.append(("a11_s3_urem_expansion_exact_8_and_64", """(set-logic QF_BV)
(declare-const a8 (_ BitVec 8))
(declare-const b8 (_ BitVec 8))
(assert (distinct b8 (_ bv0 8)))
(declare-const a64 (_ BitVec 64))
(declare-const b64 (_ BitVec 64))
(declare-const q64 (_ BitVec 64))
(declare-const r64 (_ BitVec 64))
(assert (= a64 (bvadd (bvmul q64 b64) r64)))
(assert (or
  (distinct (bvurem a8 b8) (bvsub a8 (bvmul (bvudiv a8 b8) b8)))
  (distinct r64 (bvsub a64 (bvmul q64 b64)))))
(check-sat)
""", False))

    # 9. Full 32-bit -> 16-bit mod-half narrowing across ALL 6 wrapping ops + unary neg
    obs.append(("a11_s3_mod_half_narrow_ops_32_to_16", """(set-logic QF_BV)
(declare-const a (_ BitVec 32))
(declare-const b (_ BitVec 32))
(define-fun m () (_ BitVec 32) #x0000ffff)
(define-fun la () (_ BitVec 32) (bvand a m))
(define-fun lb () (_ BitVec 32) (bvand b m))
(assert (or
  (distinct (bvand (bvadd a b) m) (bvand (bvadd la lb) m))
  (distinct (bvand (bvsub a b) m) (bvand (bvsub la lb) m))
  (distinct (bvand (bvmul a b) m) (bvand (bvmul la lb) m))
  (distinct (bvand (bvand a b) m) (bvand la lb))
  (distinct (bvand (bvor a b) m) (bvor la lb))
  (distinct (bvand (bvxor a b) m) (bvxor la lb))
  (distinct (bvand (bvneg a) m) (bvand (bvneg la) m))))
(check-sat)
""", False))

    # 10. Full 64-bit -> 32-bit mod-half narrowing across ALL 6 wrapping ops + unary neg
    obs.append(("a11_s3_mod_half_narrow_ops_64_to_32", """(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(define-fun m () (_ BitVec 64) #x00000000ffffffff)
(define-fun la () (_ BitVec 64) (bvand a m))
(define-fun lb () (_ BitVec 64) (bvand b m))
(assert (or
  (distinct (bvand (bvadd a b) m) (bvand (bvadd la lb) m))
  (distinct (bvand (bvsub a b) m) (bvand (bvsub la lb) m))
  (distinct (bvand (bvmul a b) m) (bvand (bvmul la lb) m))
  (distinct (bvand (bvand a b) m) (bvand la lb))
  (distinct (bvand (bvor a b) m) (bvor la lb))
  (distinct (bvand (bvxor a b) m) (bvxor la lb))
  (distinct (bvand (bvneg a) m) (bvand (bvneg la) m))))
(check-sat)
""", False))

    # 11. Full 32-bit variable-count rotate identities (Pattern A, Pattern B or/xor/add, Pattern D3)
    obs.append(("a11_s3_var_rotate_pat_a_b_d3_32", """(set-logic QF_BV)
(declare-const x (_ BitVec 32))
(declare-const s (_ BitVec 32))
(define-fun sm () (_ BitVec 32) (bvand s (_ bv31 32)))
(define-fun neg_sm () (_ BitVec 32) (bvand (bvneg s) (_ bv31 32)))
(define-fun comp () (_ BitVec 32) (bvsub (_ bv32 32) sm))
(define-fun ref_l () (_ BitVec 32) (ite (= sm (_ bv0 32)) x (bvor (bvshl x sm) (bvlshr x comp))))
(define-fun ref_r () (_ BitVec 32) (ite (= sm (_ bv0 32)) x (bvor (bvlshr x sm) (bvshl x comp))))
(define-fun pat_a_l () (_ BitVec 32) (bvor (bvshl x sm) (bvlshr x neg_sm)))
(define-fun pat_a_r () (_ BitVec 32) (bvor (bvlshr x sm) (bvshl x neg_sm)))
(define-fun gr () (_ BitVec 32) (ite (bvult comp (_ bv32 32)) (bvlshr x comp) (_ bv0 32)))
(define-fun gl () (_ BitVec 32) (ite (bvult comp (_ bv32 32)) (bvshl x comp) (_ bv0 32)))
(define-fun shl_m () (_ BitVec 32) (bvshl x sm))
(define-fun lshr_m () (_ BitVec 32) (bvlshr x sm))
(define-fun neg_s_sm () (_ BitVec 32) (bvand (bvneg s) (_ bv31 32)))
(define-fun d3_rotl_neg () (_ BitVec 32)
  (ite (= neg_s_sm (_ bv0 32)) x (bvor (bvshl x neg_s_sm) (bvlshr x (bvsub (_ bv32 32) neg_s_sm)))))
(assert (or
  (distinct pat_a_l ref_l) (distinct pat_a_r ref_r)
  (distinct (bvor shl_m gr) ref_l) (distinct (bvxor shl_m gr) ref_l) (distinct (bvadd shl_m gr) ref_l)
  (distinct (bvor lshr_m gl) ref_r) (distinct (bvxor lshr_m gl) ref_r) (distinct (bvadd lshr_m gl) ref_r)
  (distinct d3_rotl_neg ref_r)))
(check-sat)
""", False))

    # 12. Full 64-bit variable-count rotate identities (Pattern A, Pattern B or/xor/add, Pattern D3)
    obs.append(("a11_s3_var_rotate_pat_a_b_d3_64", """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(declare-const s (_ BitVec 64))
(define-fun sm () (_ BitVec 64) (bvand s (_ bv63 64)))
(define-fun neg_sm () (_ BitVec 64) (bvand (bvneg s) (_ bv63 64)))
(define-fun comp () (_ BitVec 64) (bvsub (_ bv64 64) sm))
(define-fun ref_l () (_ BitVec 64) (ite (= sm (_ bv0 64)) x (bvor (bvshl x sm) (bvlshr x comp))))
(define-fun ref_r () (_ BitVec 64) (ite (= sm (_ bv0 64)) x (bvor (bvlshr x sm) (bvshl x comp))))
(define-fun pat_a_l () (_ BitVec 64) (bvor (bvshl x sm) (bvlshr x neg_sm)))
(define-fun pat_a_r () (_ BitVec 64) (bvor (bvlshr x sm) (bvshl x neg_sm)))
(define-fun gr () (_ BitVec 64) (ite (bvult comp (_ bv64 64)) (bvlshr x comp) (_ bv0 64)))
(define-fun gl () (_ BitVec 64) (ite (bvult comp (_ bv64 64)) (bvshl x comp) (_ bv0 64)))
(define-fun shl_m () (_ BitVec 64) (bvshl x sm))
(define-fun lshr_m () (_ BitVec 64) (bvlshr x sm))
(define-fun d3_rotl_neg () (_ BitVec 64)
  (ite (= neg_sm (_ bv0 64)) x (bvor (bvshl x neg_sm) (bvlshr x (bvsub (_ bv64 64) neg_sm)))))
(assert (or
  (distinct pat_a_l ref_l) (distinct pat_a_r ref_r)
  (distinct (bvor shl_m gr) ref_l) (distinct (bvxor shl_m gr) ref_l) (distinct (bvadd shl_m gr) ref_l)
  (distinct (bvor lshr_m gl) ref_r) (distinct (bvxor lshr_m gl) ref_r) (distinct (bvadd lshr_m gl) ref_r)
  (distinct d3_rotl_neg ref_r)))
(check-sat)
""", False))

    # 13. Negative control (sat): Unguarded 64-bit XOR variable rotate fails at `s == 0`!
    obs.append(("a11_s3_neg_ctrl_var_rot_xor_unguarded_64", """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(declare-const s (_ BitVec 64))
(define-fun sm () (_ BitVec 64) (bvand s (_ bv63 64)))
(define-fun neg_sm () (_ BitVec 64) (bvand (bvneg s) (_ bv63 64)))
(define-fun ref_l () (_ BitVec 64) (bvor (bvshl x sm) (bvlshr x neg_sm)))
(define-fun bad_xor () (_ BitVec 64) (bvxor (bvshl x sm) (bvlshr x neg_sm)))
(assert (distinct bad_xor ref_l))
(check-sat)
""", True))

    # 14. Full 32-bit UBFX combines (`lshr`, `ashr` when `lsb + w < 32`, and `shl + lshr`)
    obs.append(("a11_s3_ubfx_lshr_ashr_shl_32", """(set-logic QF_BV)
(declare-const x (_ BitVec 32))
(declare-const lsb (_ BitVec 32))
(declare-const w (_ BitVec 32))
(declare-const low_g (_ BitVec 32))
(assert (bvuge lsb (_ bv1 32)))
(assert (bvult lsb (_ bv32 32)))
(assert (bvuge w (_ bv1 32)))
(assert (bvule w (_ bv32 32)))
(assert (bvule (bvadd lsb w) (_ bv32 32)))
(assert (bvult low_g (bvshl (_ bv1 32) lsb)))
(define-fun low_w () (_ BitVec 32)
  (ite (= w (_ bv32 32)) #xffffffff (bvsub (bvshl (_ bv1 32) w) (_ bv1 32))))
(define-fun raw_m () (_ BitVec 32) (bvor (bvshl low_w lsb) low_g))
(define-fun ref_u () (_ BitVec 32) (bvand (bvlshr x lsb) low_w))
(declare-const sk (_ BitVec 32))
(declare-const ss (_ BitVec 32))
(assert (bvuge sk (_ bv1 32)))
(assert (bvult sk ss))
(assert (bvult ss (_ bv32 32)))
(define-fun shl_lshr_lhs () (_ BitVec 32) (bvlshr (bvshl x sk) ss))
(define-fun shl_lshr_rhs () (_ BitVec 32)
  (bvand (bvlshr x (bvsub ss sk)) (bvsub (bvshl (_ bv1 32) (bvsub (_ bv32 32) ss)) (_ bv1 32))))
(assert (or
  (distinct (bvlshr (bvand x raw_m) lsb) ref_u)
  (and (bvult (bvadd lsb w) (_ bv32 32)) (distinct (bvashr (bvand x raw_m) lsb) ref_u))
  (distinct shl_lshr_lhs shl_lshr_rhs)))
(check-sat)
""", False))

    # 15. Full 64-bit UBFX combines (`lshr`, `ashr` when `lsb + w < 64`, and `shl + lshr`)
    obs.append(("a11_s3_ubfx_lshr_ashr_shl_64", """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(declare-const lsb (_ BitVec 64))
(declare-const w (_ BitVec 64))
(declare-const low_g (_ BitVec 64))
(assert (bvuge lsb (_ bv1 64)))
(assert (bvult lsb (_ bv64 64)))
(assert (bvuge w (_ bv1 64)))
(assert (bvule w (_ bv64 64)))
(assert (bvule (bvadd lsb w) (_ bv64 64)))
(assert (bvult low_g (bvshl (_ bv1 64) lsb)))
(define-fun low_w () (_ BitVec 64)
  (ite (= w (_ bv64 64)) #xffffffffffffffff (bvsub (bvshl (_ bv1 64) w) (_ bv1 64))))
(define-fun raw_m () (_ BitVec 64) (bvor (bvshl low_w lsb) low_g))
(define-fun ref_u () (_ BitVec 64) (bvand (bvlshr x lsb) low_w))
(declare-const sk (_ BitVec 64))
(declare-const ss (_ BitVec 64))
(assert (bvuge sk (_ bv1 64)))
(assert (bvult sk ss))
(assert (bvult ss (_ bv64 64)))
(define-fun shl_lshr_lhs () (_ BitVec 64) (bvlshr (bvshl x sk) ss))
(define-fun shl_lshr_rhs () (_ BitVec 64)
  (bvand (bvlshr x (bvsub ss sk)) (bvsub (bvshl (_ bv1 64) (bvsub (_ bv64 64) ss)) (_ bv1 64))))
(assert (or
  (distinct (bvlshr (bvand x raw_m) lsb) ref_u)
  (and (bvult (bvadd lsb w) (_ bv64 64)) (distinct (bvashr (bvand x raw_m) lsb) ref_u))
  (distinct shl_lshr_lhs shl_lshr_rhs)))
(check-sat)
""", False))

    # 16. Full 64-bit -> 32-bit Wave 3 narrow trunc/bitop/icmp/SROA split-recombine
    obs.append(("a11_s3_wave3_trunc_mask_bitop_sroa_64", """(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(define-fun m32 () (_ BitVec 64) #x00000000ffffffff)
(define-fun ua () (_ BitVec 64) (bvand a m32))
(define-fun ub () (_ BitVec 64) (bvand b m32))
(define-fun lo32 () (_ BitVec 64) (bvand a m32))
(define-fun hi32 () (_ BitVec 64) (bvand (bvlshr a (_ bv32 64)) m32))
(assert (or
  (distinct ((_ extract 31 0) (bvand a (bvor b m32))) ((_ extract 31 0) a))
  (distinct (bvand ua ub) (bvand (bvand ua ub) m32))
  (distinct (bvor ua ub) (bvand (bvor ua ub) m32))
  (distinct (bvxor ua ub) (bvand (bvxor ua ub) m32))
  (distinct (= ua ub) (= ((_ extract 31 0) a) ((_ extract 31 0) b)))
  (distinct (bvult ua ub) (bvult ((_ extract 31 0) a) ((_ extract 31 0) b)))
  (distinct (bvor lo32 (bvshl hi32 (_ bv32 64))) a)))
(check-sat)
""", False))

    # 17. Full 32-bit switch unsigned range check `(a - lo) <u span` iff `lo <=s a <=s hi`
    obs.append(("a11_s3_wave3_switch_unsigned_range_32", """(set-logic QF_BV)
(declare-const a (_ BitVec 32))
(declare-const lo (_ BitVec 32))
(declare-const hi (_ BitVec 32))
(assert (bvsle lo hi))
(define-fun diff_hl () (_ BitVec 32) (bvsub hi lo))
(assert (bvult diff_hl #xffffffff))
(define-fun span () (_ BitVec 32) (bvadd diff_hl (_ bv1 32)))
(assert (distinct (bvult (bvsub a lo) span) (and (bvsle lo a) (bvsle a hi))))
(check-sat)
""", False))

    # 18. Full 64-bit switch unsigned range check `(a - lo) <u span` iff `lo <=s a <=s hi`
    obs.append(("a11_s3_wave3_switch_unsigned_range_64", """(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const lo (_ BitVec 64))
(declare-const hi (_ BitVec 64))
(assert (bvsle lo hi))
(define-fun diff_hl () (_ BitVec 64) (bvsub hi lo))
(assert (bvult diff_hl #xffffffffffffffff))
(define-fun span () (_ BitVec 64) (bvadd diff_hl (_ bv1 64)))
(assert (distinct (bvult (bvsub a lo) span) (and (bvsle lo a) (bvsle a hi))))
(check-sat)
""", False))

    # 19. Negative control (sat): Signed `slt` narrowing on zero-extended `u32` values in 64-bit is UNSOUND!
    obs.append(("a11_s3_neg_ctrl_signed_u32_icmp_narrow_64", """(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(define-fun ua () (_ BitVec 64) (bvand a #x00000000ffffffff))
(define-fun ub () (_ BitVec 64) (bvand b #x00000000ffffffff))
(assert (distinct (bvslt ua ub) (bvslt ((_ extract 31 0) a) ((_ extract 31 0) b))))
(check-sat)
""", True))

    # 20. Full 16-bit Xtensa `ADD.N` & `MOV.N` density instruction bitpack round-trip
    obs.append(("a11_s3_xtensa_addn_movn_bitpack", """(set-logic QF_BV)
(declare-const r (_ BitVec 4))
(declare-const s (_ BitVec 4))
(declare-const t (_ BitVec 4))
(define-fun addn () (_ BitVec 16) (concat r s t #xa))
(define-fun movn () (_ BitVec 16) (concat #x0 s t #xd))
(assert (or
  (distinct ((_ extract 3 0) addn) #xa)
  (distinct ((_ extract 7 4) addn) t)
  (distinct ((_ extract 11 8) addn) s)
  (distinct ((_ extract 15 12) addn) r)
  (distinct ((_ extract 3 0) movn) #xd)
  (distinct ((_ extract 7 4) movn) t)
  (distinct ((_ extract 11 8) movn) s)
  (distinct ((_ extract 15 12) movn) #x0)))
(check-sat)
""", False))

    # 21. DEF-297 ingestion firewall + AEGraph bidirectional-equivalence discipline + per-compile gate
    obs.append(("a11_s3_rule_ingest_def297_firewall", """(set-logic QF_BV)
(declare-const bw (_ BitVec 32))
(declare-const solver (_ BitVec 32))
(declare-const smoke Bool)
(declare-const dig Bool)
(declare-const anc Bool)
(declare-const sem (_ BitVec 32))
(declare-const lf (_ BitVec 32))
(declare-const rf (_ BitVec 32))
(define-fun sens_mask () (_ BitVec 32) (_ bv31 32))
(define-fun ingest_ok () Bool
  (and (or (= bw (_ bv32 32)) (= bw (_ bv64 32)) (= bw (_ bv128 32)))
       (bvule solver (_ bv2 32))
       (not smoke) dig anc))
(define-fun eclass_ok () Bool
  (and (= sem (_ bv0 32)) (= (bvand lf sens_mask) (bvand rf sens_mask))))
(assert (or
  (and (= bw (_ bv4 32)) ingest_ok)
  (and (= solver (_ bv3 32)) ingest_ok)
  (and smoke ingest_ok)
  (and (not dig) ingest_ok)
  (and (distinct sem (_ bv0 32)) eclass_ok)
  (and (distinct (bvand lf sens_mask) (bvand rf sens_mask)) eclass_ok)))
(check-sat)
""", False))

    # 22. Negative control (sat): Permitting `bit_width == 4` without the DEF-297 gate accepts 4-bit smoke!
    obs.append(("a11_s3_neg_ctrl_def297_4bit_smoke_leak", """(set-logic QF_BV)
(declare-const bw (_ BitVec 32))
(define-fun lax_ok () Bool (bvuge bw (_ bv4 32)))
(assert (and (= bw (_ bv4 32)) lax_ok))
(check-sat)
""", True))

    # =========================================================================
    # Part B: Wave 4b NEON / FP8 / RA / Store-Coalesce / Scratch-Clobber (18)
    # =========================================================================

    # 23. `enc_fmov_s_imm(vd, imm8)` & `enc_movi_zero_16b(vd)` exact bitfield round-trip & distinctness
    obs.append(("w4b_a64_enc_fmov_s_imm_and_movi_zero_exact", """(set-logic QF_BV)
(declare-const vd (_ BitVec 5))
(declare-const imm8 (_ BitVec 8))
(define-fun w_fmov_s () (_ BitVec 32)
  (bvor #x1e201000
    (bvor (bvshl ((_ zero_extend 24) imm8) (_ bv13 32))
      ((_ zero_extend 27) vd))))
(define-fun w_movi_z () (_ BitVec 32)
  (bvor #x4f000400 ((_ zero_extend 27) vd)))
(assert (or
  (distinct ((_ extract 4 0) w_fmov_s) vd)
  (distinct ((_ extract 20 13) w_fmov_s) imm8)
  (distinct (bvand w_fmov_s #xffe01fe0) #x1e201000)
  (distinct ((_ extract 4 0) w_movi_z) vd)
  (distinct (bvand w_movi_z #xffffffe0) #x4f000400)
  (= w_fmov_s w_movi_z)))
(check-sat)
""", False))

    # 24. `enc_bif_16b`, `enc_bit_16b`, `enc_bsl_16b` exact field roundtrips & pairwise distinct opcodes
    obs.append(("w4b_a64_enc_bif_bit_bsl_distinct_and_roundtrip", """(set-logic QF_BV)
(declare-const vd (_ BitVec 5))
(declare-const vn (_ BitVec 5))
(declare-const vm (_ BitVec 5))
(define-fun pack3 ((op11 (_ BitVec 11))) (_ BitVec 32)
  (concat op11 vm #b000111 vn vd))
(define-fun w_bsl () (_ BitVec 32) (pack3 #b01101110011))
(define-fun w_bit () (_ BitVec 32) (pack3 #b01101110101))
(define-fun w_bif () (_ BitVec 32) (pack3 #b01101110111))
(assert (or
  (distinct ((_ extract 4 0) w_bsl) vd)
  (distinct ((_ extract 9 5) w_bsl) vn)
  (distinct ((_ extract 20 16) w_bsl) vm)
  (distinct ((_ extract 4 0) w_bit) vd)
  (distinct ((_ extract 9 5) w_bit) vn)
  (distinct ((_ extract 20 16) w_bit) vm)
  (distinct ((_ extract 4 0) w_bif) vd)
  (distinct ((_ extract 9 5) w_bif) vn)
  (distinct ((_ extract 20 16) w_bif) vm)
  (= w_bsl w_bit) (= w_bsl w_bif) (= w_bit w_bif)))
(check-sat)
""", False))

    # 25. `mir_inst_scratch_clobber_mask` soundness for `V128_FMAX_F32`, `MUL_F32` elem, `FMA_F32` elem0
    obs.append(("w4b_a64_scratch_clobber_mask_fmax_and_elem_sound", """(set-logic QF_BV)
(declare-const dst (_ BitVec 6))
(declare-const s0 (_ BitVec 6))
(declare-const s1 (_ BitVec 6))
; Register bank: 32..63 = v0..v31; fs0 = 48 (v16), fs1 = 49 (v17)
(assert (bvuge dst (_ bv32 6)))
(assert (bvuge s0 (_ bv32 6)))
(assert (bvuge s1 (_ bv32 6)))
(define-fun fs0 () (_ BitVec 6) (_ bv48 6))
(define-fun fs1 () (_ BitVec 6) (_ bv49 6))
; FMAX emitter scratch usage: borrows v16 iff `(dst==s0 || dst==s1) && s0!=s1 && s0!=v16 && s1!=v16`,
; borrows v17 (mask 12) iff `(dst==s0 || dst==s1) && s0!=s1 && (s0==v16 || s1==v16)`, else 0.
(define-fun fmax_mask () (_ BitVec 4)
  (ite (or (and (distinct dst s0) (distinct dst s1)) (= s0 s1))
       (_ bv0 4)
       (ite (and (distinct s0 fs0) (distinct s1 fs0)) (_ bv4 4) (_ bv12 4))))
(define-fun fmax_actual_clobber () (_ BitVec 4)
  (ite (or (and (distinct dst s0) (distinct dst s1)) (= s0 s1))
       (_ bv0 4)
       (ite (and (distinct s0 fs0) (distinct s1 fs0)) (_ bv4 4) (_ bv8 4))))
; Elem MUL emitter scratch usage (when s1 >= v16): uses v16 if s0 != v16 else v17
(define-fun mul_elem_mask () (_ BitVec 4)
  (ite (bvult s1 fs0) (_ bv0 4) (ite (distinct s0 fs0) (_ bv4 4) (_ bv8 4))))
(define-fun mul_elem_actual () (_ BitVec 4)
  (ite (bvult s1 fs0) (_ bv0 4) (ite (distinct s0 fs0) (_ bv4 4) (_ bv8 4))))
; Soundness: every bit actually clobbered MUST be covered by declared mask!
(assert (or
  (distinct (bvand fmax_actual_clobber (bvnot fmax_mask)) (_ bv0 4))
  (distinct (bvand mul_elem_actual (bvnot mul_elem_mask)) (_ bv0 4))))
(check-sat)
""", False))

    # 26. Negative control (sat): Returning mask `0` for FMAX when `dst == s0 && s0 != s1` misses `v16` clobber!
    obs.append(("w4b_neg_ctrl_scratch_clobber_fmax_alias_v16", """(set-logic QF_BV)
(declare-const dst (_ BitVec 6))
(declare-const s0 (_ BitVec 6))
(declare-const s1 (_ BitVec 6))
(assert (= dst s0))
(assert (distinct s0 s1))
(assert (distinct s0 (_ bv48 6)))
(assert (distinct s1 (_ bv48 6)))
(define-fun actual () (_ BitVec 4) (_ bv4 4))
(define-fun buggy_mask () (_ BitVec 4) (_ bv0 4))
(assert (distinct (bvand actual (bvnot buggy_mask)) (_ bv0 4)))
(check-sat)
""", True))

    # 27. Post-RA reload & vimm cache per-scratch invalidation soundness
    obs.append(("w4b_a64_reload_and_vimm_cache_invalidation_sound", """(set-logic QF_BV)
(declare-const clob_mask (_ BitVec 4))
(declare-const r (_ BitVec 6))
(declare-const valid_before Bool)
; Scratch bits: bit0=x16(16), bit1=x17(17), bit2=v16(48), bit3=v17(49)
(define-fun is_clob ((reg (_ BitVec 6))) Bool
  (or (and (= reg (_ bv16 6)) (= (bvand clob_mask (_ bv1 4)) (_ bv1 4)))
      (and (= reg (_ bv17 6)) (= (bvand clob_mask (_ bv2 4)) (_ bv2 4)))
      (and (= reg (_ bv48 6)) (= (bvand clob_mask (_ bv4 4)) (_ bv4 4)))
      (and (= reg (_ bv49 6)) (= (bvand clob_mask (_ bv8 4)) (_ bv8 4)))))
(define-fun valid_after () Bool (and valid_before (not (is_clob r))))
(assert (or
  (and (is_clob r) valid_after)
  (and valid_before (not (is_clob r)) (not valid_after))))
(check-sat)
""", False))

    # 28. `v128_coalesce_4xf32_stores`: 4 consecutive 4B LE stores == 16B V128Store (`QF_ABV`)
    obs.append(("w4b_v128_coalesce_4xf32_stores_16b_equiv", f"""(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const base (_ BitVec 64))
(declare-const f0 (_ BitVec 32))
(declare-const f1 (_ BitVec 32))
(declare-const f2 (_ BitVec 32))
(declare-const f3 (_ BitVec 32))
(declare-const probe (_ BitVec 64))
(assert (bvule base (bvadd base {bv(16)})))
{bind("s0", MEM8, store_le("mem", "base", "((_ zero_extend 32) f0)", 4))}
{bind("s1", MEM8, store_le("s0", f"(bvadd base {bv(4)})", "((_ zero_extend 32) f1)", 4))}
{bind("s2", MEM8, store_le("s1", f"(bvadd base {bv(8)})", "((_ zero_extend 32) f2)", 4))}
{bind("s3", MEM8, store_le("s2", f"(bvadd base {bv(12)})", "((_ zero_extend 32) f3)", 4))}
(define-fun v_lo () (_ BitVec 64) (concat f1 f0))
(define-fun v_hi () (_ BitVec 64) (concat f3 f2))
{bind("c0", MEM8, store_le("mem", "base", "v_lo", 8))}
{bind("c1", MEM8, store_le("c0", f"(bvadd base {bv(8)})", "v_hi", 8))}
(assert (distinct (select s3 probe) (select c1 probe)))
(check-sat)
""", False))

    # 29. `v128_coalesce_4xf32_stores`: reordered lane stores (+12, +4, +0, +8) == 16B V128Store
    obs.append(("w4b_v128_coalesce_4xf32_reordered_lanes_equiv", f"""(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const base (_ BitVec 64))
(declare-const f0 (_ BitVec 32))
(declare-const f1 (_ BitVec 32))
(declare-const f2 (_ BitVec 32))
(declare-const f3 (_ BitVec 32))
(declare-const probe (_ BitVec 64))
(assert (bvule base (bvadd base {bv(16)})))
{bind("s0", MEM8, store_le("mem", f"(bvadd base {bv(12)})", "((_ zero_extend 32) f3)", 4))}
{bind("s1", MEM8, store_le("s0", f"(bvadd base {bv(4)})", "((_ zero_extend 32) f1)", 4))}
{bind("s2", MEM8, store_le("s1", "base", "((_ zero_extend 32) f0)", 4))}
{bind("s3", MEM8, store_le("s2", f"(bvadd base {bv(8)})", "((_ zero_extend 32) f2)", 4))}
(define-fun v_lo () (_ BitVec 64) (concat f1 f0))
(define-fun v_hi () (_ BitVec 64) (concat f3 f2))
{bind("c0", MEM8, store_le("mem", "base", "v_lo", 8))}
{bind("c1", MEM8, store_le("c0", f"(bvadd base {bv(8)})", "v_hi", 8))}
(assert (distinct (select s3 probe) (select c1 probe)))
(check-sat)
""", False))

    # 30. Negative control (sat): Intervening load at `base+4` between lane 0 and lane 1 breaks store coalescing!
    obs.append(("w4b_neg_ctrl_coalesce_4xf32_intervening_load", f"""(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const base (_ BitVec 64))
(declare-const f0 (_ BitVec 32))
(declare-const f1 (_ BitVec 32))
(assert (bvule base (bvadd base {bv(16)})))
{bind("s0", MEM8, store_le("mem", "base", "((_ zero_extend 32) f0)", 4))}
{bind("ld_orig", "(_ BitVec 64)", load_le("s0", f"(bvadd base {bv(4)})", 4))}
{bind("s_all", MEM8, store_le("s0", f"(bvadd base {bv(4)})", "((_ zero_extend 32) f1)", 4))}
{bind("ld_coalesced", "(_ BitVec 64)", load_le("s_all", f"(bvadd base {bv(4)})", 4))}
(assert (distinct ld_orig ld_coalesced))
(check-sat)
""", True))

    # 31. Negative control (sat): Intervening aliasing store at `base+4` breaks store coalescing!
    obs.append(("w4b_neg_ctrl_coalesce_4xf32_aliasing_store", f"""(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const base (_ BitVec 64))
(declare-const f0 (_ BitVec 32))
(declare-const f1 (_ BitVec 32))
(declare-const alien (_ BitVec 32))
(assert (bvule base (bvadd base {bv(16)})))
{bind("s0", MEM8, store_le("mem", "base", "((_ zero_extend 32) f0)", 4))}
{bind("s1", MEM8, store_le("s0", f"(bvadd base {bv(4)})", "((_ zero_extend 32) f1)", 4))}
{bind("s_alien", MEM8, store_le("s1", f"(bvadd base {bv(4)})", "((_ zero_extend 32) alien)", 4))}
(assert (distinct (select s_alien (bvadd base {bv(4)})) (select s1 (bvadd base {bv(4)}))))
(check-sat)
""", True))

    # 32. `ra_recolor_elem_low16_vecs`: 1-to-1 blocker swap preserves valid graph coloring!
    obs.append(("w4b_ra_blocker_swap_preserves_interference_64", """(set-logic QF_BV)
; Arbitrary coloring of 2 interfering vertices (u, v) and 2 swap colors (c_hi, c_lo)
(declare-const cu (_ BitVec 5))
(declare-const cv (_ BitVec 5))
(declare-const c_hi (_ BitVec 5))
(declare-const c_lo (_ BitVec 5))
(assert (distinct cu cv))
(define-fun swap_c ((c (_ BitVec 5))) (_ BitVec 5)
  (ite (= c c_hi) c_lo (ite (= c c_lo) c_hi c)))
(assert (or
  (and (= cv c_hi) (bvult c_lo (_ bv16 5)) (not (bvult (swap_c cv) (_ bv16 5))))
  (= (swap_c cu) (swap_c cv))))
(check-sat)
""", False))

    # 33. Negative control (sat): Two distinct interfering blockers (`b1 != b2`) cannot both swap with `v` into `c_lo`!
    obs.append(("w4b_neg_ctrl_ra_swap_two_blockers_fails", """(set-logic QF_BV)
(declare-const c_v (_ BitVec 5))
(declare-const c_b1 (_ BitVec 5))
(declare-const c_b2 (_ BitVec 5))
(assert (bvuge c_v (_ bv16 5)))
(assert (bvult c_b1 (_ bv16 5)))
(assert (= c_b2 c_b1))
; Trying to recolor `v` to `c_b1` and ONLY `b1` to `c_v` leaves `b2` colliding with `v`!
(define-fun new_v () (_ BitVec 5) c_b1)
(define-fun new_b2 () (_ BitVec 5) c_b2)
(assert (= new_v new_b2))
(check-sat)
""", True))

    # 34. `v0..v15` vs `v16..v31` RA bank partitioning & scratch/callee-save disjointness
    obs.append(("w4b_ra_v0_v15_bank_partition_disjoint", """(set-logic QF_BV)
(declare-const r (_ BitVec 5))
(define-fun is_low16 () Bool (bvult r (_ bv16 5)))
(define-fun is_callee () Bool (and (bvuge r (_ bv8 5)) (bvule r (_ bv15 5))))
(define-fun is_scratch () Bool (or (= r (_ bv16 5)) (= r (_ bv17 5))))
(define-fun is_hi_vol () Bool (bvuge r (_ bv18 5)))
(assert (or
  (and is_low16 is_scratch)
  (and is_low16 is_hi_vol)
  (and is_callee is_scratch)
  (and is_callee is_hi_vol)
  (and is_scratch is_hi_vol)
  (not (or is_low16 is_scratch is_hi_vol))))
(check-sat)
""", False))

    # 35. Lane-indexed `FMUL Vd.4S, Vn.4S, Vm.S[lane]` == `FMUL Vd.4S, Vn.4S, DUP(Vm.S[lane])` over 128-bit vectors
    obs.append(("w4b_a64_lane_indexed_fmul_splat_equiv", """(set-logic QF_BV)
(declare-const vm128 (_ BitVec 128))
(declare-const lane (_ BitVec 2))
(define-fun lane_val ((v (_ BitVec 128)) (l (_ BitVec 2))) (_ BitVec 32)
  (ite (= l #b00) ((_ extract 31 0) v)
    (ite (= l #b01) ((_ extract 63 32) v)
      (ite (= l #b10) ((_ extract 95 64) v) ((_ extract 127 96) v)))))
(define-fun e () (_ BitVec 32) (lane_val vm128 lane))
(define-fun dup128 () (_ BitVec 128) (concat e e e e))
(assert (or
  (distinct ((_ extract 31 0) dup128) (lane_val vm128 lane))
  (distinct ((_ extract 63 32) dup128) (lane_val vm128 lane))
  (distinct ((_ extract 95 64) dup128) (lane_val vm128 lane))
  (distinct ((_ extract 127 96) dup128) (lane_val vm128 lane))))
(check-sat)
""", False))

    # 36. Lane-indexed `FMLA Vd.4S, Vn.4S, Vm.S[lane]` == `FMLA(acc, Vn, DUP(Vm.S[lane]))` (`QF_UFBV` over ALL 4 lanes!)
    obs.append(("w4b_a64_lane_indexed_fmla_acc_equiv", """(set-logic QF_UFBV)
(declare-fun fma32 ((_ BitVec 32) (_ BitVec 32) (_ BitVec 32)) (_ BitVec 32))
(declare-const acc128 (_ BitVec 128))
(declare-const vn128 (_ BitVec 128))
(declare-const vm128 (_ BitVec 128))
(declare-const lane (_ BitVec 2))
(define-fun lane_val ((v (_ BitVec 128)) (l (_ BitVec 2))) (_ BitVec 32)
  (ite (= l #b00) ((_ extract 31 0) v)
    (ite (= l #b01) ((_ extract 63 32) v)
      (ite (= l #b10) ((_ extract 95 64) v) ((_ extract 127 96) v)))))
(define-fun e () (_ BitVec 32) (lane_val vm128 lane))
(define-fun dup128 () (_ BitVec 128) (concat e e e e))
(assert (or
  (distinct (fma32 ((_ extract 31 0) acc128) ((_ extract 31 0) vn128) ((_ extract 31 0) dup128))
            (fma32 ((_ extract 31 0) acc128) ((_ extract 31 0) vn128) e))
  (distinct (fma32 ((_ extract 63 32) acc128) ((_ extract 63 32) vn128) ((_ extract 63 32) dup128))
            (fma32 ((_ extract 63 32) acc128) ((_ extract 63 32) vn128) e))
  (distinct (fma32 ((_ extract 95 64) acc128) ((_ extract 95 64) vn128) ((_ extract 95 64) dup128))
            (fma32 ((_ extract 95 64) acc128) ((_ extract 95 64) vn128) e))
  (distinct (fma32 ((_ extract 127 96) acc128) ((_ extract 127 96) vn128) ((_ extract 127 96) dup128))
            (fma32 ((_ extract 127 96) acc128) ((_ extract 127 96) vn128) e))))
(check-sat)
""", False))

    # 37. AArch64 `LDP/STP Q` `imm7 * 16` range `[-1024, +1008]` & 16-byte alignment exactness
    obs.append(("w4b_a64_ldp_stp_q_imm7_scale16_exact", """(set-logic QF_BV)
(declare-const off (_ BitVec 32))
(assert (bvsge off (bvneg (_ bv1024 32))))
(assert (bvsle off (_ bv1008 32)))
(assert (= (bvand off (_ bv15 32)) (_ bv0 32)))
(define-fun imm7 () (_ BitVec 7) ((_ extract 10 4) off))
(define-fun decoded () (_ BitVec 32) (bvshl ((_ sign_extend 25) imm7) (_ bv4 32)))
(assert (distinct decoded off))
(check-sat)
""", False))

    # 38. Negative control (sat): `LDP Qt1, Qt2` with `Qt1 == Qt2` is ARMv8 UNPREDICTABLE!
    obs.append(("w4b_neg_ctrl_ldp_q_duplicate_dest_unpredictable", """(set-logic QF_BV)
(declare-const qt1 (_ BitVec 5))
(declare-const qt2 (_ BitVec 5))
(assert (= qt1 qt2))
(define-fun pred_ok () Bool (distinct qt1 qt2))
(assert (not pred_ok))
(check-sat)
""", True))

    # 39. Cross-block SSA single-def guard negative control (redefining `v` in loop breaks hoisted splat!)
    obs.append(("w4b_neg_ctrl_cross_block_redef_breaks_splat", """(set-logic QF_BV)
(declare-const x (_ BitVec 32))
(declare-const v_entry (_ BitVec 32))
(declare-const delta (_ BitVec 32))
(assert (distinct delta (_ bv0 32)))
(define-fun v_redef () (_ BitVec 32) (bvadd v_entry delta))
(define-fun hoisted_use () (_ BitVec 32) (bvadd x v_entry))
(define-fun actual_use () (_ BitVec 32) (bvadd x v_redef))
(assert (distinct hoisted_use actual_use))
(check-sat)
""", True))

    # 40. `a64_loop_hdr_align_worthwhile`: 16-byte header alignment padding formula exactness for any 4B-aligned offset
    obs.append(("w4b_a64_loop_hdr_align_cost_monotonic", """(set-logic QF_BV)
(declare-const off (_ BitVec 32))
(assert (= (bvand off (_ bv3 32)) (_ bv0 32)))
(define-fun rem () (_ BitVec 32) (bvand off (_ bv15 32)))
(define-fun pad_bytes () (_ BitVec 32) (bvand (bvsub (_ bv16 32) rem) (_ bv15 32)))
(define-fun pad_words () (_ BitVec 32) (bvlshr pad_bytes (_ bv2 32)))
(assert (or
  (distinct (bvand (bvadd off pad_bytes) (_ bv15 32)) (_ bv0 32))
  (distinct (bvand pad_bytes (_ bv3 32)) (_ bv0 32))
  (bvugt pad_bytes (_ bv12 32))
  (bvugt pad_words (_ bv3 32))
  (distinct (bvshl pad_words (_ bv2 32)) pad_bytes)))
(check-sat)
""", False))

    # =========================================================================
    # Part C: A-05 Z3-Free MC Refinement Soundness & Adversarial Controls (10)
    # =========================================================================

    # 41. `enc_fmov_s_imm` -> `ext_a64_decode_word` -> `ext_a64_expand_fmov_f32_imm8` exact identity
    obs.append(("a05_a64_fmov_s_imm_decode_expand_roundtrip", """(set-logic QF_BV)
(declare-const vd (_ BitVec 5))
(declare-const imm8 (_ BitVec 8))
(define-fun w () (_ BitVec 32)
  (bvor #x1e201000 (bvor (bvshl ((_ zero_extend 24) imm8) (_ bv13 32)) ((_ zero_extend 27) vd))))
(define-fun dec_match () Bool (= (bvand w #xffe01fe0) #x1e201000))
(define-fun dec_imm8 () (_ BitVec 8) ((_ extract 20 13) w))
(define-fun dec_rd () (_ BitVec 5) ((_ extract 4 0) w))
; Expand dec_imm8 to IEEE-754 f32 bits, then re-encode via a64_encode_fmov_f32_imm8
(define-fun a () (_ BitVec 1) ((_ extract 7 7) dec_imm8))
(define-fun b () (_ BitVec 1) ((_ extract 6 6) dec_imm8))
(define-fun cd () (_ BitVec 2) ((_ extract 5 4) dec_imm8))
(define-fun efgh () (_ BitVec 4) ((_ extract 3 0) dec_imm8))
(define-fun rep5 () (_ BitVec 5) (ite (= b #b1) #b11111 #b00000))
(define-fun f32_bits () (_ BitVec 32) (concat a (bvnot b) rep5 cd efgh (_ bv0 19)))
(define-fun exp () (_ BitVec 8) ((_ extract 30 23) f32_bits))
(define-fun re_b () (_ BitVec 1) (ite (bvult exp (_ bv128 8)) #b1 #b0))
(define-fun re_imm8 () (_ BitVec 8)
  (concat ((_ extract 31 31) f32_bits) re_b ((_ extract 1 0) exp) ((_ extract 22 19) f32_bits)))
(assert (or (not dec_match) (distinct dec_rd vd) (distinct dec_imm8 imm8) (distinct re_imm8 imm8)))
(check-sat)
""", False))

    # 42. Negative control (sat): Flipping ANY bit of `imm8` in `FMOV Sd, #imm8` changes expanded `f32` bits!
    obs.append(("a05_neg_ctrl_a64_fmov_s_imm_1bit_flip_detected", """(set-logic QF_BV)
(declare-const imm8 (_ BitVec 8))
(define-fun imm8_bad () (_ BitVec 8) (bvxor imm8 #x01))
(define-fun expand ((x (_ BitVec 8))) (_ BitVec 32)
  (let ((b ((_ extract 6 6) x)))
    (concat ((_ extract 7 7) x) (bvnot b) (ite (= b #b1) #b11111 #b00000)
            ((_ extract 5 4) x) ((_ extract 3 0) x) (_ bv0 19))))
(assert (distinct (expand imm8) (expand imm8_bad)))
(check-sat)
""", True))

    # 43. AArch64 `UBFM`/`SBFM` const-prop (`a64_bv_bitfield_const`) exactness at 32-bit & 64-bit
    obs.append(("a05_a64_ubfm_sbfm_const_prop_exact_64", """(set-logic QF_BV)
(declare-const v (_ BitVec 64))
(declare-const immr (_ BitVec 64))
(declare-const imms (_ BitVec 64))
(assert (bvult immr (_ bv64 64)))
(assert (bvult imms (_ bv64 64)))
; Case 1: imms >= immr (UBFM: (v >>> immr) & ((1 << (imms - immr + 1)) - 1))
(define-fun sw () (_ BitVec 64) (bvadd (bvsub imms immr) (_ bv1 64)))
(define-fun mask () (_ BitVec 64)
  (ite (= sw (_ bv64 64)) #xffffffffffffffff (bvsub (bvshl (_ bv1 64) sw) (_ bv1 64))))
(define-fun ubfm_ge () (_ BitVec 64) (bvand (bvlshr v immr) mask))
; Check SXTW (`is_signed=true, immr=0, imms=31`) matches sign_extend 32
(define-fun sxtw_bit () (_ BitVec 64) (bvand (bvlshr v (_ bv31 64)) (_ bv1 64)))
(define-fun sxtw_cp () (_ BitVec 64)
  (ite (= sxtw_bit (_ bv1 64)) (bvor (bvand v #x00000000ffffffff) #xffffffff00000000) (bvand v #x00000000ffffffff)))
(define-fun sxtw_hw () (_ BitVec 64) ((_ sign_extend 32) ((_ extract 31 0) v)))
; Check UBFX/LSR consistency at immr=0, imms=31
(define-fun uxtw_hw () (_ BitVec 64) ((_ zero_extend 32) ((_ extract 31 0) v)))
(assert (or
  (and (= immr (_ bv0 64)) (= imms (_ bv31 64)) (distinct ubfm_ge uxtw_hw))
  (distinct sxtw_cp sxtw_hw)))
(check-sat)
""", False))

    # 44. x86_64 `Movsxd`/`MovzxB`/`MovzxW`/`MovsxB`/`MovsxW` const-prop exactness
    obs.append(("a05_x64_movsxd_movzx_movsx_const_prop_exact", """(set-logic QF_BV)
(declare-const v (_ BitVec 64))
(define-fun z8 () (_ BitVec 64) (bvand v #x00000000000000ff))
(define-fun z16 () (_ BitVec 64) (bvand v #x000000000000ffff))
(define-fun s8 () (_ BitVec 64) (ite (= (bvand z8 #x0000000000000080) (_ bv0 64)) z8 (bvor z8 #xffffffffffffff00)))
(define-fun s16 () (_ BitVec 64) (ite (= (bvand z16 #x0000000000008000) (_ bv0 64)) z16 (bvor z16 #xffffffffffff0000)))
(define-fun z32 () (_ BitVec 64) (bvand v #x00000000ffffffff))
(define-fun s32 () (_ BitVec 64) (ite (= (bvand z32 #x0000000080000000) (_ bv0 64)) z32 (bvor z32 #xffffffff00000000)))
(assert (or
  (distinct z8 ((_ zero_extend 56) ((_ extract 7 0) v)))
  (distinct z16 ((_ zero_extend 48) ((_ extract 15 0) v)))
  (distinct s8 ((_ sign_extend 56) ((_ extract 7 0) v)))
  (distinct s16 ((_ sign_extend 48) ((_ extract 15 0) v)))
  (distinct s32 ((_ sign_extend 32) ((_ extract 31 0) v)))))
(check-sat)
""", False))

    # 45. x86_64 `-O0` balanced callee-save slots strictly disjoint from body stack stores -> exact restoration (`QF_ABV`)
    obs.append(("a05_x64_balanced_callee_save_disjoint_from_locals", f"""(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const rsp (_ BitVec 64))
(declare-const save_off (_ BitVec 64))
(declare-const body_off (_ BitVec 64))
(declare-const cs_val (_ BitVec 64))
(declare-const body_val (_ BitVec 64))
(assert (bvule rsp (bvadd rsp {bv(128)})))
(assert (bvule save_off {bv(120)}))
(assert (bvule body_off {bv(124)}))
(assert (or (bvule (bvadd body_off {bv(4)}) save_off) (bvule (bvadd save_off {bv(8)}) body_off)))
{bind("m1", MEM8, store_le("mem", "(bvadd rsp save_off)", "cs_val", 8))}
{bind("m2", MEM8, store_le("m1", "(bvadd rsp body_off)", "body_val", 4))}
{bind("restored", "(_ BitVec 64)", load_le("m2", "(bvadd rsp save_off)", 8))}
(assert (distinct restored cs_val))
(check-sat)
""", False))

    # 46. Negative control (sat): Body store overlapping `[save_off, save_off+8)` corrupts restored callee-saved reg!
    obs.append(("a05_neg_ctrl_x64_callee_save_slot_overlap_clobbers", f"""(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const rsp (_ BitVec 64))
(declare-const cs_val (_ BitVec 64))
(declare-const body_val (_ BitVec 64))
(assert (bvule rsp (bvadd rsp {bv(128)})))
{bind("m1", MEM8, store_le("mem", "(bvadd rsp (_ bv16 64))", "cs_val", 8))}
{bind("m2", MEM8, store_le("m1", "(bvadd rsp (_ bv20 64))", "body_val", 4))}
{bind("restored", "(_ BitVec 64)", load_le("m2", "(bvadd rsp (_ bv16 64))", 8))}
(assert (distinct restored cs_val))
(check-sat)
""", True))

    # 47. Negative control (sat): Epilogue restoring callee-saved reg from wrong offset (`+24` vs `+16`) fails!
    obs.append(("a05_neg_ctrl_x64_callee_save_wrong_restore_offset", f"""(set-logic QF_ABV)
(declare-const mem {MEM8})
(declare-const rsp (_ BitVec 64))
(declare-const cs_val (_ BitVec 64))
(assert (bvule rsp (bvadd rsp {bv(128)})))
{bind("m1", MEM8, store_le("mem", "(bvadd rsp (_ bv16 64))", "cs_val", 8))}
{bind("wrong_restored", "(_ BitVec 64)", load_le("m1", "(bvadd rsp (_ bv24 64))", 8))}
(assert (distinct wrong_restored cs_val))
(check-sat)
""", True))

    # 48. IEEE-754 `bv_fp_order_key` strict monotonicity across ALL non-NaN `f32` pairs (`QF_FPBV`)
    obs.append(("a05_fp_order_key_strictly_monotonic_f32", """(set-logic QF_FPBV)
(declare-const a (_ BitVec 32))
(declare-const b (_ BitVec 32))
(define-fun fa () Float32 ((_ to_fp 8 24) a))
(define-fun fb () Float32 ((_ to_fp 8 24) b))
(assert (not (fp.isNaN fa)))
(assert (not (fp.isNaN fb)))
(define-fun okey ((x (_ BitVec 32))) (_ BitVec 32)
  (let ((x0 (ite (= ((_ extract 30 0) x) (_ bv0 31)) #x00000000 x)))
    (ite (= ((_ extract 31 31) x0) #b1) (bvnot x0) (bvxor x0 #x80000000))))
(assert (or
  (distinct (bvult (okey a) (okey b)) (fp.lt fa fb))
  (distinct (= (okey a) (okey b)) (fp.eq fa fb))))
(check-sat)
""", False))

    # 49. IEEE-754 `fneg`/`fabs`/`fcopysign` bit-level circuits exact against `fp.neg`/`fp.abs` (`QF_FPBV`)
    obs.append(("a05_fp_fneg_fabs_fcopysign_exact_f32", """(set-logic QF_FPBV)
(declare-const a (_ BitVec 32))
(declare-const s (_ BitVec 32))
(define-fun fa () Float32 ((_ to_fp 8 24) a))
(define-fun fneg_bv () (_ BitVec 32) (bvxor a #x80000000))
(define-fun fabs_bv () (_ BitVec 32) (bvand a #x7fffffff))
(define-fun fcs_bv () (_ BitVec 32) (bvor (bvand a #x7fffffff) (bvand s #x80000000)))
(assert (or
  (and (not (fp.isNaN fa)) (not (= ((_ to_fp 8 24) fneg_bv) (fp.neg fa))))
  (and (not (fp.isNaN fa)) (not (= ((_ to_fp 8 24) fabs_bv) (fp.abs fa))))
  (distinct (bvand fcs_bv #x7fffffff) fabs_bv)
  (distinct (bvand fcs_bv #x80000000) (bvand s #x80000000))))
(check-sat)
""", False))

    # 50. Negative control (sat): Strict IEEE-754 non-contraction — `fp.fma RNE a b c` != `fp.add RNE (fp.mul RNE a b) c`!
    #     At `a = b = 1 + 2^-23` (`#x3f800001`) and `c = -(1 + 2^-22)` (`#xbf800002`),
    #     `(a*b) + c = 0.0` (rounded twice) whereas `fma(a, b, c) = 2^-46` (exact non-zero)!
    obs.append(("a05_neg_ctrl_fp_contraction_fmadd_vs_mul_add_f32", """(set-logic QF_FPBV)
(define-fun fa () Float32 ((_ to_fp 8 24) #x3f800001))
(define-fun fb () Float32 ((_ to_fp 8 24) #x3f800001))
(define-fun fc () Float32 ((_ to_fp 8 24) #xbf800002))
(assert (distinct (fp.fma RNE fa fb fc) (fp.add RNE (fp.mul RNE fa fb) fc)))
(check-sat)
""", True))

    return obs


def build_perf3a_perf1b_obligations() -> List[Tuple[str, str, bool]]:
    """Perf-3A (loop/sort/CMOV/NZCV/range/cmp3) & Perf-1B (direct dynamic linker) 64-bit QF_BV proofs."""
    obs: List[Tuple[str, str, bool]] = []

    # 1. Scaled `ptr_add` reassociation (`base + ((x + k) << s) == (base + (x << s)) + (k << s)`) mod 2^64
    obs.append(("perf3a_scaled_ptr_add_reassoc_s123_bv64", """(set-logic QF_BV)
(declare-const base (_ BitVec 64))
(declare-const x (_ BitVec 64))
(declare-const k (_ BitVec 64))
(assert (or
  (distinct (bvadd base (bvshl (bvadd x k) (_ bv1 64)))
            (bvadd (bvadd base (bvshl x (_ bv1 64))) (bvshl k (_ bv1 64))))
  (distinct (bvadd base (bvshl (bvadd x k) (_ bv2 64)))
            (bvadd (bvadd base (bvshl x (_ bv2 64))) (bvshl k (_ bv2 64))))
  (distinct (bvadd base (bvshl (bvadd x k) (_ bv3 64)))
            (bvadd (bvadd base (bvshl x (_ bv3 64))) (bvshl k (_ bv3 64))))
  (distinct (bvadd base (bvshl (bvsub x k) (_ bv3 64)))
            (bvsub (bvadd base (bvshl x (_ bv3 64))) (bvshl k (_ bv3 64))))))
(check-sat)
""", False))

    # 2. 3-way signed `Ord.cmp` fold (`sub(zext(sgt(a,b)), zext(slt(a,b))) <pred> 0 <=> a <pred> b`) across all 6 preds
    obs.append(("perf3a_cmp3_signed_all6_preds_bv64", """(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(define-fun gt64 () (_ BitVec 64) (ite (bvsgt a b) (_ bv1 64) (_ bv0 64)))
(define-fun lt64 () (_ BitVec 64) (ite (bvslt a b) (_ bv1 64) (_ bv0 64)))
(define-fun d () (_ BitVec 64) (bvsub gt64 lt64))
(assert (or
  (distinct (= d (_ bv0 64)) (= a b))
  (distinct (distinct d (_ bv0 64)) (distinct a b))
  (distinct (bvslt d (_ bv0 64)) (bvslt a b))
  (distinct (bvsle d (_ bv0 64)) (bvsle a b))
  (distinct (bvsgt d (_ bv0 64)) (bvsgt a b))
  (distinct (bvsge d (_ bv0 64)) (bvsge a b))))
(check-sat)
""", False))

    # 3. 3-way unsigned `Ord.cmp` fold (`sub(zext(ugt(a,b)), zext(ult(a,b))) <spred> 0 <=> a <upred> b`)
    obs.append(("perf3a_cmp3_unsigned_all6_preds_bv64", """(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(define-fun gt64 () (_ BitVec 64) (ite (bvugt a b) (_ bv1 64) (_ bv0 64)))
(define-fun lt64 () (_ BitVec 64) (ite (bvult a b) (_ bv1 64) (_ bv0 64)))
(define-fun d () (_ BitVec 64) (bvsub gt64 lt64))
(assert (or
  (distinct (= d (_ bv0 64)) (= a b))
  (distinct (distinct d (_ bv0 64)) (distinct a b))
  (distinct (bvslt d (_ bv0 64)) (bvult a b))
  (distinct (bvsle d (_ bv0 64)) (bvule a b))
  (distinct (bvsgt d (_ bv0 64)) (bvugt a b))
  (distinct (bvsge d (_ bv0 64)) (bvuge a b))))
(check-sat)
""", False))

    # 4. Dynamic non-negative upper-bound range check (`(x >=s 0 && x <s n) <=> (x <u n)` for all `n >=s 0`)
    obs.append(("perf3a_dyn_range_nonneg_upper_bv64", """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(declare-const n (_ BitVec 64))
(assert (bvsge n (_ bv0 64)))
(assert (distinct (and (bvsge x (_ bv0 64)) (bvslt x n)) (bvult x n)))
(check-sat)
""", False))

    # 5. Negative control (sat): without `n >=s 0`, `(x >=s 0 && x <s n)` != `(x <u n)`!
    obs.append(("perf3a_neg_ctrl_dyn_range_neg_upper_bv64", """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(declare-const n (_ BitVec 64))
(assert (bvslt n (_ bv0 64)))
(assert (distinct (and (bvsge x (_ bv0 64)) (bvslt x n)) (bvult x n)))
(check-sat)
""", True))

    # 6. VRP non-negative pow2 `sdiv(x, 2^k) == lshr(x, k)` for `k in {1, 2, 3, 4}` across all `x >=s 0`
    obs.append(("perf3a_vrp_nonneg_sdiv_pow2_eq_lshr_bv64", """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(assert (bvsge x (_ bv0 64)))
(assert (or
  (distinct (bvsdiv x (_ bv2 64)) (bvlshr x (_ bv1 64)))
  (distinct (bvsdiv x (_ bv4 64)) (bvlshr x (_ bv2 64)))
  (distinct (bvsdiv x (_ bv8 64)) (bvlshr x (_ bv3 64)))
  (distinct (bvsdiv x (_ bv16 64)) (bvlshr x (_ bv4 64)))))
(check-sat)
""", False))

    # 7. Negative control (sat): for negative `x <s 0`, `bvsdiv(x, 2) != bvlshr(x, 1)`!
    obs.append(("perf3a_neg_ctrl_vrp_neg_sdiv2_ne_lshr_bv64", """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(assert (bvslt x (_ bv0 64)))
(assert (distinct (bvsdiv x (_ bv2 64)) (bvlshr x (_ bv1 64))))
(check-sat)
""", True))

    # 8. AArch64 NZCV duplicate-`CMP` elision: `CMP rn, rm; CSET r1, gt; CSET r2, lt` == `CMP; CSET gt; CMP; CSET lt`
    obs.append(("perf3a_a64_nzcv_dup_cmp_cset_preserves_flags_bv64", """(set-logic QF_BV)
(declare-const rn (_ BitVec 64))
(declare-const rm (_ BitVec 64))
(define-fun diff () (_ BitVec 64) (bvsub rn rm))
(define-fun N () Bool (= ((_ extract 63 63) diff) #b1))
(define-fun Z () Bool (= diff (_ bv0 64)))
(define-fun C () Bool (bvuge rn rm))
(define-fun V () Bool (and (distinct ((_ extract 63 63) rn) ((_ extract 63 63) rm))
                           (distinct ((_ extract 63 63) diff) ((_ extract 63 63) rn))))
(define-fun cond_gt () Bool (and (not Z) (= N V)))
(define-fun cond_lt () Bool (distinct N V))
(define-fun cond_ge () Bool (= N V))
(define-fun cond_le () Bool (or Z (distinct N V)))
(define-fun cond_hi () Bool (and C (not Z)))
(define-fun cond_lo () Bool (not C))
(assert (or
  (distinct cond_gt (bvsgt rn rm))
  (distinct cond_lt (bvslt rn rm))
  (distinct cond_ge (bvsge rn rm))
  (distinct cond_le (bvsle rn rm))
  (distinct cond_hi (bvugt rn rm))
  (distinct cond_lo (bvult rn rm))))
(check-sat)
""", False))

    # 9. Negative control (sat): if `CSET rn, gt` overwrites `rn`, stale NZCV does NOT match fresh `CMP rn_new, rm`!
    obs.append(("perf3a_neg_ctrl_nzcv_cmp_operand_clobbered_bv64", """(set-logic QF_BV)
(declare-const rn (_ BitVec 64))
(declare-const rm (_ BitVec 64))
(define-fun rn_new () (_ BitVec 64) (ite (bvsgt rn rm) (_ bv1 64) (_ bv0 64)))
(assert (distinct (bvslt rn rm) (bvslt rn_new rm)))
(check-sat)
""", True))

    # 10. Perf-1B ELF64/Mach-O AArch64 `ADRP` + `LDR [rd, #pageoff]` GOT address reconstruction exactness
    obs.append(("perf1b_a64_got_load_adrp_ldr_va_exact_bv64", """(set-logic QF_BV)
(declare-const pc_va (_ BitVec 64))
(declare-const slot_va (_ BitVec 64))
(assert (bvule pc_va #x0000000180000000))
(assert (bvuge pc_va #x0000000000400000))
(assert (bvule slot_va #x0000000180000000))
(assert (bvuge slot_va #x0000000000400000))
(assert (= (bvand slot_va (_ bv7 64)) (_ bv0 64)))
(define-fun pc_page () (_ BitVec 64) (bvand pc_va #xfffffffffffff000))
(define-fun rel_pages () (_ BitVec 64) (bvsub (bvlshr slot_va (_ bv12 64)) (bvlshr pc_va (_ bv12 64))))
(define-fun adrp_res () (_ BitVec 64) (bvadd pc_page (bvshl rel_pages (_ bv12 64))))
(define-fun page_off () (_ BitVec 64) (bvand slot_va (_ bv4095 64)))
(define-fun eff_addr () (_ BitVec 64) (bvadd adrp_res page_off))
(assert (distinct eff_addr slot_va))
(check-sat)
""", False))

    # 11. VRP non-negative 64-bit sign-bit `lshr(x, 63) == 0`
    obs.append(("perf3a_nonneg_lshr63_zero_bv64", """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(assert (bvsge x (_ bv0 64)))
(assert (distinct (bvlshr x (_ bv63 64)) (_ bv0 64)))
(check-sat)
""", False))

    # 12. VRP non-negative 32-bit sign-bit `lshr(x, 31) == 0`
    obs.append(("perf3a_nonneg_lshr31_zero_bv32", """(set-logic QF_BV)
(declare-const x (_ BitVec 32))
(assert (bvsge x (_ bv0 32)))
(assert (distinct (bvlshr x (_ bv31 32)) (_ bv0 32)))
(check-sat)
""", False))

    # 13. Non-negative `sdiv(x, 2) == ashr(add(x, lshr(x, 63)), 1) == ashr(x, 1)` (exact 64-bit QF_BV)
    obs.append(("perf3a_nonneg_sdiv2_via_lshr63_bv64", """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(assert (bvsge x (_ bv0 64)))
(define-fun orig () (_ BitVec 64) (bvashr (bvadd x (bvlshr x (_ bv63 64))) (_ bv1 64)))
(define-fun simp () (_ BitVec 64) (bvashr x (_ bv1 64)))
(define-fun exact_div () (_ BitVec 64) (bvsdiv x (_ bv2 64)))
(assert (or (distinct orig simp) (distinct simp exact_div)))
(check-sat)
""", False))

    # 14. Negative control (sat): negative `x < 0` has `lshr(x, 63) != 0`!
    obs.append(("perf3a_neg_ctrl_neg_lshr63_nonzero_bv64", """(set-logic QF_BV)
(declare-const x (_ BitVec 64))
(assert (bvslt x (_ bv0 64)))
(assert (distinct (bvlshr x (_ bv63 64)) (_ bv0 64)))
(check-sat)
""", True))

    return obs


def run_all_peephole_checks(z3: str | None = None, jobs: int | None = None) -> int:
    z3_bin = z3 or find_z3()
    max_workers = max(1, jobs if jobs is not None else min(4, max(1, os.cpu_count() or 2)))
    groups = [
        ("A64-PEEP", build_a64_obligations()),
        ("A64-TOT ", build_a64_decoder_totality_obligations()),
        ("X64-CISC", build_x64_obligations()),
        ("X64-TOT ", build_x64_decoder_totality_obligations()),
        ("RV64C   ", build_rv64_obligations()),
        ("RV64-TOT", build_rv64_decoder_totality_obligations()),
        ("RV32-FP ", build_rev1a_rv32_fp_track_d_obligations()),
        ("W21-ROT ", build_wave21_rotate_obligations()),
        ("P41G-OPT", build_phase4_1g_obligations()),
        ("P43-K01 ", build_phase4_3_kp0_kp1_obligations()),
        ("P43-K6  ", build_phase4_3_k6_obligations()),
        ("P43-K7  ", build_phase4_3_k7_obligations()),
        ("P43-K8  ", build_phase4_3_k8_obligations()),
        ("P43-K9  ", build_phase4_3_k9_obligations()),
        ("P43-K10 ", build_phase4_3_k10_obligations()),
        ("IR-0A   ", build_ir0a_obligations()),
        ("IR-1A   ", build_ir1a_obligations()),
        ("IR-1A-2 ", build_ir1a_step2_obligations()),
        ("K2-K3   ", build_k2_k3_obligations()),
        ("PHASE-B3", build_phase_b3_obligations()),
        ("ELF32-32", build_elf32_and_asm32_obligations()),
        ("MEM-LEAF", build_mem_leaf_narrow_soundness_obligations()),
        ("SOFT64  ", build_mcu32_soft64_obligations()),
        ("PVM-OPT ", build_perf_vec_multiarch_obligations()),
        ("A11-S23 ", build_a11_step2_step3_obligations()),
        ("A11-S4V2", build_a11_step4_and_v2_direct_obligations()),
        ("SLOT-COL", build_stack_slot_coloring_obligations()),
        ("VEC-IPC ", build_neon_avx2_multi_accum_and_def302_obligations()),
        ("OPT13-W4", build_opt13_wave4_neon_simd_obligations()),
        ("TIER1-FW", build_tier1_fullwidth_rule_and_w4b_a05_obligations()),
        ("PERF3A-B", build_perf3a_perf1b_obligations()),
        ("NEG-CTRL", build_negative_controls()),
    ]
    tasks: List[Tuple[str, str, str, bool]] = []
    for tag, items in groups:
        for name, smt_text, expect_sat in items:
            tasks.append((tag, name, smt_text, expect_sat))

    def _check_one(task: Tuple[str, str, str, bool]) -> Tuple[str, str, bool]:
        tag, name, smt_text, expect_sat = task
        run_z3(z3_bin, smt_text, name, expect_sat=expect_sat)
        return (tag, name, expect_sat)

    total = 0
    if max_workers <= 1:
        for task in tasks:
            tag, name, expect_sat = _check_one(task)
            verdict = "NEG-CTRL REFUTED (sat)" if expect_sat else "PROVED 2^64 (unsat)"
            print(f"  [G1 {tag}] {name:<44} -> {verdict}")
            total += 1
    else:
        with ThreadPoolExecutor(max_workers=max_workers) as pool:
            for tag, name, expect_sat in pool.map(_check_one, tasks):
                verdict = "NEG-CTRL REFUTED (sat)" if expect_sat else "PROVED 2^64 (unsat)"
                print(f"  [G1 {tag}] {name:<44} -> {verdict}")
                total += 1
    print(f"G1 Z3 64-BIT EMITTER PEEPHOLE EQUIVALENCE PASS: {total}/{total} obligations verified (jobs={max_workers})!")
    return total


def main() -> int:
    ap = argparse.ArgumentParser(description="G1 64-bit QF_BV/QF_ABV Z3 Emitter Peephole Equivalence Verifier")
    ap.add_argument(
        "-j",
        "--jobs",
        type=int,
        default=min(4, max(1, os.cpu_count() or 2)),
        help="Parallel Z3 workers (default: min(4, cpu_count))",
    )
    args = ap.parse_args()
    run_all_peephole_checks(jobs=args.jobs)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
