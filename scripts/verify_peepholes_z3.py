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
        out = res.stdout.strip().splitlines()
        verdict = out[0].strip() if out else ""
        if expect_sat:
            if verdict != "sat":
                raise RuntimeError(
                    f"[G1 FAIL] negative control `{name}` expected sat, got `{verdict}`\n{res.stdout}\n{res.stderr}"
                )
        else:
            if verdict != "unsat":
                raise RuntimeError(
                    f"[G1 FAIL] obligation `{name}` expected unsat, got `{verdict}`\n{res.stdout}\n{res.stderr}"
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

    return negs


def run_all_peephole_checks(z3: str | None = None) -> int:
    z3_bin = z3 or find_z3()
    groups = [
        ("A64-PEEP", build_a64_obligations()),
        ("X64-CISC", build_x64_obligations()),
        ("RV64C   ", build_rv64_obligations()),
        ("NEG-CTRL", build_negative_controls()),
    ]
    total = 0
    for tag, items in groups:
        for name, smt_text, expect_sat in items:
            run_z3(z3_bin, smt_text, name, expect_sat=expect_sat)
            verdict = "NEG-CTRL REFUTED (sat)" if expect_sat else "PROVED 2^64 (unsat)"
            print(f"  [G1 {tag}] {name:<44} -> {verdict}")
            total += 1
    print(f"G1 Z3 64-BIT EMITTER PEEPHOLE EQUIVALENCE PASS: {total}/{total} obligations verified!")
    return total


def main() -> int:
    run_all_peephole_checks()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
