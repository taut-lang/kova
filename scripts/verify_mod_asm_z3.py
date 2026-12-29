#!/usr/bin/env python3
"""Wave 22 Formal Assembler (`mod_asm`) Z3 QF_BV Encoder Verifier (R3 Source-Driven).

Directly parses live production encoder constants, bit-scattering field slices (`enc_s`/`enc_b`/`enc_j`),
register-bank guards, lockability tables, two-pass branch return semantics, and immediate bounds from
Kova's `.taut` sources (`asm_parse/regs.taut`, `mod_asm/{emit_a64,emit_x64,emit_rv64,obj_bridge}.taut`, and
`target/{aarch64,x86_64,riscv32}/*.taut`), then symbolically proves in Z3 `QF_BV` against independent
ISA specifications (ARMv8 ARM, Intel SDM, RISC-V ISA):

  1. Production-to-ISA equivalence + bitfield non-overlap + exact fixed-opcode bits + exact
     `decode(encode(inst)) == inst` round-trip (including live-parsed RV64 S/B/J immediate bit-scattering!).
  2. Unrestricted-input bi-directional `iff` soundness AND completeness across ALL validators:
     - ARM64 `mov`, `add`/`sub`/`adds`/`subs`, and `and`/`orr`/`eor`/`ands` SP/XZR register banks,
     - ARM64 `add`/`sub` imm12+lsl12, `mov wD, #imm32`, `lsl`/`lsr`/`asr` shift bounds, `svc` `uimm16`,
       PC-relative `b`/`cbz`/`tbz` displacements, `stp`/`ldr` scaled offsets,
     - x86_64 SIB validator (`%rsp` index rejection + scale set `{1,2,4,8}`), REX+ModRM+SIB,
       `imm16`/`simm32`/`shift8`, 3-byte VEX (`0xC4`), and `x64_is_lockable_inst` RMW+Mem legality,
     - RV64 `rv64_require_reg` GPR-only bank + 0..31 bounds, R-type + RV64A atomics, I-type `imm12`,
       64b/32b shifts (`shamt6`/`shamt5`), Zicsr (`uimm5` + `csr`), and live-parsed S/B/U/J packing.
  3. Non-vacuous Two-Pass Assembler Size Invariant derived directly from BOTH branches of
     `asm_verify_pass2_item_len` & `asm_verify_pass2_sec_len` in `mod_asm/obj_bridge.taut`.
  4. 12 live SOURCE-TEXT mutation controls (`expect_sat=True`) that mutate copies of the actual
     `.taut` source files and run `extract_production_spec_from_sources(...)` -> real positive Z3
     obligation builders, proving every production bug is caught end-to-end through extraction + Z3!
"""

from __future__ import annotations

from dataclasses import dataclass
import os
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Dict, FrozenSet, List, Tuple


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
                    f"[MOD_ASM_Z3 FAIL] mutation control `{name}` expected sat, got `{verdict}`\n"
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
# 0. Live Production Source Extraction (Mechanically Tethers Z3 to `.taut`)
# =========================================================================

# Canonical Intel SDM Vol. 2A lockable RMW mnemonics (+ non-lockable sentinel ops for Z3 domain)
X64_LOCK_UNIVERSE: Tuple[str, ...] = (
    "xadd", "cmpxchg", "xchg", "add", "sub", "adc", "sbb",
    "and", "or", "xor", "inc", "dec", "neg", "not",
    "mov", "lea", "cmp", "test", "push", "pop", "shl", "imul",
)
INTEL_SDM_LOCKABLE_SET: FrozenSet[str] = frozenset({
    "xadd", "cmpxchg", "xchg", "add", "sub", "adc", "sbb",
    "and", "or", "xor", "inc", "dec", "neg", "not",
})


@dataclass(frozen=True)
class BitSliceArm:
    """Parsed `pack_bits` arm mapping `(u >> src_shift) & src_mask` into destination bits `[dst_hi:dst_lo]`."""
    dst_hi: int
    dst_lo: int
    src_shift: int
    src_mask: int


@dataclass(frozen=True)
class ProdSpec:
    # AArch64 live-extracted opcode constants, bank guards & bounds
    a64_orr_base: int
    a64_add_imm_base: int
    a64_addsub_ext_base: int
    a64_orn_base: int
    a64_movz_base: int
    a64_svc_hi11: int
    a64_svc_lo5: int
    a64_b_op6: int
    a64_cbz_base: int
    a64_tbz_op6: int
    a64_stp_base: int
    a64_ldr_base: int
    a64_ldaddal_hi11: int
    a64_casal_hi11: int
    a64_casal_mid6: int
    a64_stlxr_base: int
    a64_uimm16_min: int
    a64_uimm16_max: int
    a64_addsub_imm12_max: int
    a64_mov32_min: int
    a64_mov32_max: int
    a64_shift64_max: int
    a64_shift32_max: int
    a64_bank_gpr_or_zr: FrozenSet[int]
    a64_bank_gpr_or_sp: FrozenSet[int]
    a64_mov_d_banks: FrozenSet[int]
    a64_mov_s_banks: FrozenSet[int]
    a64_mov_forbids_sp_zr: bool
    a64_mov_forbids_zr_sp: bool
    a64_mov_trailing_ret: bool
    a64_addsub_rn_pred: str    # "gpr_or_sp" | "gpr_or_zr" | "false"
    a64_addsub_flag_dst: str
    a64_addsub_noflag_dst: str
    a64_logical_rn_pred: str
    a64_logical_flag_dst: str
    a64_logical_noflag_dst: str
    # x86_64 live-extracted constants, bounds & lock table
    x64_rex_hi4: int
    x64_vex3_lead: int
    x64_simm32_min: int
    x64_simm32_max: int
    x64_imm8_min: int
    x64_imm8_max: int
    x64_imm16_min: int
    x64_imm16_max: int
    x64_imm32_min: int
    x64_imm32_max: int
    x64_imm_w8_uses_simm32: bool
    x64_imm_invalid_w_ok: bool
    x64_shift8_max: int
    x64_sib_allow_rsp: bool
    x64_lock_requires_mem: bool
    x64_lockable_ops: FrozenSet[str]
    # RISC-V 64 live-extracted constants, `u` masks, bit-scattering slices & bounds
    rv64_b_opcode: int
    rv64_j_opcode: int
    rv64_s_umask: int
    rv64_b_umask: int
    rv64_j_umask: int
    rv64_s_slices: Tuple[BitSliceArm, ...]
    rv64_b_slices: Tuple[BitSliceArm, ...]
    rv64_j_slices: Tuple[BitSliceArm, ...]
    rv64_imm12_min: int
    rv64_imm12_max: int
    rv64_uimm20_max: int
    rv64_uimm5_max: int
    rv64_shamt64_max: int
    rv64_shamt32_max: int
    rv64_req_checks_kind: bool
    rv64_req_checks_valid: bool
    rv64_req_checks_gpr_bank: bool
    rv64_req_reg_min: int
    rv64_req_reg_max: int
    # Two-pass size invariant branch outcomes parsed DIRECTLY from `mod_asm/obj_bridge.taut`!
    two_pass_mismatch_ok: bool
    two_pass_match_ok: bool


PROD_FILES: Tuple[str, ...] = (
    "mod_asm/emit_a64.taut",
    "asm_parse/regs.taut",
    "mod_asm/emit_x64.taut",
    "mod_asm/emit_rv64.taut",
    "mod_asm/obj_bridge.taut",
    "target/aarch64/aarch64.taut",
    "target/aarch64/aarch64_isa.taut",
    "target/aarch64/aarch64_isa_mem.taut",
    "target/aarch64/ext_tier1.taut",
    "target/x86_64/x86_64.taut",
    "target/riscv32/riscv32.taut",
)


def load_production_sources(repo_root: str) -> Dict[str, str]:
    out: Dict[str, str] = {}
    for rel in PROD_FILES:
        full = os.path.join(repo_root, rel)
        if not os.path.isfile(full):
            raise RuntimeError(f"[PROD_EXTRACT FAIL] missing production file `{rel}`")
        with open(full, "r", encoding="utf-8") as f:
            out[rel] = f.read()
    return out


def _extract_fn_body(src: str, fn_name: str, rel_path: str) -> str:
    m = re.search(rf"\b(?:pub\s+)?(?:pure\s+)?fn\s+{re.escape(fn_name)}\b", src)
    if not m:
        raise RuntimeError(f"[PROD_EXTRACT FAIL] function `{fn_name}` not found in `{rel_path}`")
    # Locate the function's opening `{` skipping any `requires`/`ensures` contract clauses (which may contain `{ ... }`)!
    pos = m.end()
    paren_depth = 0
    brace = -1
    while pos < len(src):
        ch = src[pos]
        if ch == "(":
            paren_depth += 1
        elif ch == ")" and paren_depth > 0:
            paren_depth -= 1
        elif ch == "{" and paren_depth == 0:
            # Verify we're not inside a `requires`/`ensures` line (which is indented before `\n{`)
            line_start = src.rfind("\n", 0, pos) + 1
            line_prefix = src[line_start:pos].lstrip()
            if not (line_prefix.startswith("requires") or line_prefix.startswith("ensures")):
                brace = pos
                break
        pos += 1
    if brace < 0:
        raise RuntimeError(f"[PROD_EXTRACT FAIL] missing body `{{` for `{fn_name}` in `{rel_path}`")
    depth = 0
    i = brace
    while i < len(src):
        ch = src[i]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return src[brace : i + 1]
        i += 1
    raise RuntimeError(f"[PROD_EXTRACT FAIL] unbalanced braces for `{fn_name}` in `{rel_path}`")


def _extract_one(text: str, pattern: str, desc: str) -> int:
    m = re.search(pattern, text)
    if not m:
        raise RuntimeError(f"[PROD_EXTRACT FAIL] could not extract {desc} via /{pattern}/")
    return int(m.group(1), 0)


BANK_CONST_MAP: Dict[str, int] = {
    "REG_BANK_GPR": 0,
    "REG_BANK_SP": 1,
    "REG_BANK_ZR": 2,
}


def _strip_line_comments(text: str) -> str:
    return "\n".join(re.sub(r"//.*", "", ln) for ln in text.splitlines())


def _parse_bank_set(expr: str, var_name: str, ctx: str) -> FrozenSet[int]:
    """Strictly parse `var == REG_BANK_* || ...` disjunction via `re.fullmatch`, failing closed on `&&` or extra ops!"""
    s = _strip_line_comments(expr).strip()
    if s.startswith("{") and s.endswith("}"):
        s = s[1:-1].strip()
    norm = " ".join(s.split())
    pat = rf"{re.escape(var_name)} == REG_BANK_[A-Z]+(?: \|\| {re.escape(var_name)} == REG_BANK_[A-Z]+)*"
    if not re.fullmatch(pat, norm):
        raise RuntimeError(f"[PROD_EXTRACT FAIL] unexpected bank-set expression in `{ctx}`: {norm!r}")
    found = set()
    for term in norm.split(" || "):
        nm = term.split(" == ", 1)[1].strip()
        if nm not in BANK_CONST_MAP:
            raise RuntimeError(f"[PROD_EXTRACT FAIL] unknown bank constant `{nm}` in `{ctx}`")
        found.add(BANK_CONST_MAP[nm])
    return frozenset(found)


def _parse_mov_banks_fn(body: str) -> Tuple[FrozenSet[int], FrozenSet[int], bool, bool, bool]:
    """Strictly parse the ENTIRE `a64_mov_reg_banks_valid` body via `re.fullmatch`, rejecting any unmodeled clauses!"""
    clean = _strip_line_comments(body).strip()
    if not (clean.startswith("{") and clean.endswith("}")):
        raise RuntimeError("[PROD_EXTRACT FAIL] malformed body in `a64_mov_reg_banks_valid`")
    norm = " ".join(clean[1:-1].strip().split())
    m = re.fullmatch(
        r"let d_ok = (?P<d_expr>[^{}]+?) "
        r"let s_ok = (?P<s_expr>[^{}]+?) "
        r"if !d_ok \|\| !s_ok \{ return false \} "
        r"(?:if (?P<forbid_cond>[^{}]+?) \{ return false \} )?"
        r"(?:return )?(?P<tail>true|false)",
        norm,
    )
    if not m:
        raise RuntimeError(f"[PROD_EXTRACT FAIL] unexpected statement/clause in `a64_mov_reg_banks_valid`: {norm!r}")
    d_banks = _parse_bank_set(m.group("d_expr"), "dst_bank", "a64_mov_reg_banks_valid d_ok")
    s_banks = _parse_bank_set(m.group("s_expr"), "src_bank", "a64_mov_reg_banks_valid s_ok")
    forbids_sp_zr = False
    forbids_zr_sp = False
    fcond = m.group("forbid_cond")
    if fcond is not None:
        for raw_disj in fcond.split(" || "):
            disj = raw_disj.strip()
            mp = re.fullmatch(
                r"\(?\s*dst_bank == (REG_BANK_[A-Z]+) && src_bank == (REG_BANK_[A-Z]+)\s*\)?",
                disj,
            )
            if not mp:
                raise RuntimeError(
                    f"[PROD_EXTRACT FAIL] unexpected forbid clause `{disj}` in `a64_mov_reg_banks_valid`"
                )
            d_nm, s_nm = mp.group(1), mp.group(2)
            if d_nm == "REG_BANK_SP" and s_nm == "REG_BANK_ZR":
                forbids_sp_zr = True
            elif d_nm == "REG_BANK_ZR" and s_nm == "REG_BANK_SP":
                forbids_zr_sp = True
            else:
                raise RuntimeError(
                    f"[PROD_EXTRACT FAIL] unexpected forbidden bank pair `({d_nm}, {s_nm})` in `a64_mov_reg_banks_valid`"
                )
    trailing_ret = m.group("tail") == "true"
    return (d_banks, s_banks, forbids_sp_zr, forbids_zr_sp, trailing_ret)


def _parse_bank_helper(expr: str) -> str:
    if expr in (
        "a64_bank_is_gpr_or_sp",
        "a64_bank_is_gpr_or_sp(dst_bank)",
        "(rn_bank == REG_BANK_GPR || rn_bank == REG_BANK_SP)",
    ):
        return "gpr_or_sp"
    if expr in (
        "a64_bank_is_gpr_or_zr",
        "a64_bank_is_gpr_or_zr(dst_bank)",
        "(rn_bank == REG_BANK_GPR || rn_bank == REG_BANK_ZR)",
    ):
        return "gpr_or_zr"
    if expr == "false":
        return "false"
    raise RuntimeError(f"[PROD_EXTRACT FAIL] unexpected A64 bank helper expression: {expr!r}")


def _parse_a64_bank_fn(body: str, fn_name: str) -> Tuple[str, str, str]:
    """Strictly `re.fullmatch` the ENTIRE body of `a64_{addsub,logical}_imm_banks_valid`."""
    clean = _strip_line_comments(body).strip()
    if not (clean.startswith("{") and clean.endswith("}")):
        raise RuntimeError(f"[PROD_EXTRACT FAIL] malformed body in `{fn_name}`")
    norm = " ".join(clean[1:-1].strip().split())
    m = re.fullmatch(
        r"if !(?:(?P<rn_fn>a64_bank_is_gpr_or_(?:sp|zr))\(rn_bank\)|(?P<rn_inline>\(rn_bank == REG_BANK_GPR \|\| rn_bank == REG_BANK_(?:SP|ZR)\))) \{ return false \} "
        r"if is_flag \{ (?P<f_dst>a64_bank_is_gpr_or_(?:sp|zr)\(dst_bank\)|false) \} "
        r"else \{ (?P<nf_dst>a64_bank_is_gpr_or_(?:sp|zr)\(dst_bank\)|false) \}",
        norm,
    )
    if not m:
        raise RuntimeError(f"[PROD_EXTRACT FAIL] unexpected body in `{fn_name}`: {norm!r}")
    rn_expr = m.group("rn_fn") or m.group("rn_inline")
    return (
        _parse_bank_helper(rn_expr),
        _parse_bank_helper(m.group("f_dst")),
        _parse_bank_helper(m.group("nf_dst")),
    )


def _parse_u_mask(body: str, fn_name: str, expected_var: str) -> int:
    """Strictly parse the ENTIRE body `{ let u = <var> & <mask>; pack_bits[UInt32](...) }` of `enc_{s,b,j}`, rejecting extra/shadowing statements!"""
    clean = _strip_line_comments(body).strip()
    if not (clean.startswith("{") and clean.endswith("}")):
        raise RuntimeError(f"[PROD_EXTRACT FAIL] malformed body in `{fn_name}`")
    norm = " ".join(clean[1:-1].strip().split())
    m = re.match(rf"let u = {re.escape(expected_var)} & (0x[0-9a-fA-F]+|\d+) pack_bits\[UInt32\]\(", norm)
    if not m:
        raise RuntimeError(f"[PROD_EXTRACT FAIL] unexpected body structure in `{fn_name}`: {norm!r}")
    i = m.end()
    depth = 1
    while i < len(norm) and depth > 0:
        ch = norm[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif ch in "{};\"'":
            raise RuntimeError(f"[PROD_EXTRACT FAIL] unexpected block/statement/string inside `pack_bits` in `{fn_name}`: {norm!r}")
        i += 1
    if depth != 0 or i != len(norm):
        raise RuntimeError(f"[PROD_EXTRACT FAIL] unexpected trailing tokens after `pack_bits` in `{fn_name}`: {norm!r}")
    return int(m.group(1), 0)


def _parse_x64_imm_width_bounds(body: str) -> Tuple[int, int, int, int, int, int, bool, bool]:
    """Strictly `re.fullmatch` the ENTIRE `if / else if / else` chain of `x64_check_imm_width_bounds`."""
    clean = _strip_line_comments(body).strip()
    if not (clean.startswith("{") and clean.endswith("}")):
        raise RuntimeError("[PROD_EXTRACT FAIL] malformed body in `x64_check_imm_width_bounds`")
    norm = " ".join(clean[1:-1].strip().split())
    m = re.fullmatch(
        r"if w == 1 \{ v >= (-?\d+) && v <= (-?\d+) \} "
        r"else if w == 2 \{ v >= (-?\d+) && v <= (-?\d+) \} "
        r"else if w == 4 \{ v >= (-?\d+) && v <= (-?\d+) \} "
        r"else if w == 8 \{ (x64_check_simm32_bounds\(v\)|false) \} "
        r"else \{ (true|false) \}",
        norm,
    )
    if not m:
        raise RuntimeError(f"[PROD_EXTRACT FAIL] unexpected branch structure in `x64_check_imm_width_bounds`: {norm!r}")
    return (
        int(m.group(1), 0),
        int(m.group(2), 0),
        int(m.group(3), 0),
        int(m.group(4), 0),
        int(m.group(5), 0),
        int(m.group(6), 0),
        m.group(7) == "x64_check_simm32_bounds(v)",
        m.group(8) == "true",
    )


def _parse_pack_bits_u_slices(body: str, fn_name: str) -> Tuple[BitSliceArm, ...]:
    """Extract every `(u >> shift) & mask` or `u & mask` bit-slice arm from a `pack_bits[UInt32](...)` call."""
    marker = "pack_bits[UInt32]("
    start = body.find(marker)
    if start < 0:
        raise RuntimeError(f"[PROD_EXTRACT FAIL] missing pack_bits[UInt32] in `{fn_name}`")
    i = start + len(marker)
    depth = 1
    end = -1
    while i < len(body):
        if body[i] == "(":
            depth += 1
        elif body[i] == ")":
            depth -= 1
            if depth == 0:
                end = i
                break
        i += 1
    if end < 0:
        raise RuntimeError(f"[PROD_EXTRACT FAIL] unbalanced pack_bits[UInt32] in `{fn_name}`")
    inner = body[start + len(marker) : end]
    arms: List[BitSliceArm] = []
    for raw_arm in inner.split(","):
        arm = raw_arm.strip()
        if not arm or ":" not in arm:
            continue
        lhs, rhs = [x.strip() for x in arm.split(":", 1)]
        if ".." in lhs:
            hi_s, lo_s = lhs.split("..", 1)
            dst_hi, dst_lo = int(hi_s.strip(), 0), int(lo_s.strip(), 0)
        else:
            dst_hi = dst_lo = int(lhs, 0)
        m_sh = re.fullmatch(r"\(\s*u\s*>>\s*(\d+)\s*\)\s*&\s*(0x[0-9a-fA-F]+|\d+)", rhs)
        m_lo = re.fullmatch(r"u\s*&\s*(0x[0-9a-fA-F]+|\d+)", rhs)
        if m_sh:
            arms.append(BitSliceArm(dst_hi, dst_lo, int(m_sh.group(1), 0), int(m_sh.group(2), 0)))
        elif m_lo:
            arms.append(BitSliceArm(dst_hi, dst_lo, 0, int(m_lo.group(1), 0)))
    if not arms:
        raise RuntimeError(f"[PROD_EXTRACT FAIL] no `u` immediate slices found in `{fn_name}`")
    return tuple(arms)


def _parse_single_result_expr(expr: str, ctx: str, require_return: bool) -> bool:
    """Strictly parse a SINGLE `Ok(true)` or `Err(f?"...")` statement via `re.fullmatch`, rejecting trailing statements or non-returning `Err(...)`!"""
    s = expr.strip()
    has_ret = s.startswith("return ")
    if require_return and not has_ret:
        raise RuntimeError(f"[PROD_EXTRACT FAIL] missing `return` in `{ctx}`: {s!r}")
    if has_ret:
        s = s[7:].strip()
    if s == "Ok(true)":
        return True
    if re.fullmatch(r'Err\(\s*f?"(?:[^"\\]|\\.)*"\s*\)', s, re.S):
        return False
    raise RuntimeError(f"[PROD_EXTRACT FAIL] unrecognized or multi-statement result expression in `{ctx}`: {s!r}")


def _split_if_block(inner: str, cond_pat: str) -> Tuple[bool, str, str]:
    """Match a leading `if <cond> { <blk> } <tail>` using balanced braces (handling `{var}` inside f-strings)."""
    m = re.match(rf"if\s+{cond_pat}\s*\{{", inner)
    if not m:
        return (False, "", "")
    i = m.end()
    depth = 1
    end = -1
    while i < len(inner):
        if inner[i] == "{":
            depth += 1
        elif inner[i] == "}":
            depth -= 1
            if depth == 0:
                end = i
                break
        i += 1
    if end < 0:
        return (False, "", "")
    return (True, inner[m.end() : end].strip(), inner[end + 1 :].strip())


def _parse_two_pass_fn_outcomes(body: str, lhs_var: str, rhs_var: str, fn_name: str) -> Tuple[bool, bool]:
    """Strictly parse `(mismatch_ok, match_ok)` from `asm_verify_pass2_*`, failing closed on extra statements/branches!"""
    clean = _strip_line_comments(body).strip()
    if not (clean.startswith("{") and clean.endswith("}")):
        raise RuntimeError(f"[PROD_EXTRACT FAIL] malformed body in `{fn_name}`")
    inner = clean[1:-1].strip()
    # Exact guarded form: ZERO statements before `if lhs != rhs`, explicit `return` in mismatch block, single tail expression!
    ok_cmp, mis_blk, mat_tail = _split_if_block(inner, rf"{re.escape(lhs_var)}\s*!=\s*{re.escape(rhs_var)}")
    if ok_cmp:
        mis_ok = _parse_single_result_expr(mis_blk, f"{fn_name} mismatch branch", require_return=True)
        mat_ok = _parse_single_result_expr(mat_tail, f"{fn_name} match tail", require_return=False)
        return (mis_ok, mat_ok)
    # Dropped-comparison form: `if false { ... } <tail>` -> BOTH match and mismatch execute `<tail>`!
    ok_false, _dead_blk, false_tail = _split_if_block(inner, r"false")
    if ok_false:
        tail_ok = _parse_single_result_expr(false_tail, f"{fn_name} dropped-cmp tail", require_return=False)
        return (tail_ok, tail_ok)
    # Bare single-expression body (comparison completely removed): faithfully returns `(tail_ok, tail_ok)`!
    if "{" not in inner:
        tail_ok = _parse_single_result_expr(inner, f"{fn_name} bare body", require_return=False)
        return (tail_ok, tail_ok)
    # Any unexpected extra `return Err(...)` or unmodeled control-flow -> fail closed!
    raise RuntimeError(f"[PROD_EXTRACT FAIL] unexpected extra statement or branch in `{fn_name}`")


def extract_production_spec_from_sources(sources: Dict[str, str]) -> ProdSpec:
    """Parse real production encoder constants, bit-scattering slices, and guards directly from `.taut` text."""
    emit_a64 = sources["mod_asm/emit_a64.taut"]
    regs_src = sources["asm_parse/regs.taut"]
    emit_x64 = sources["mod_asm/emit_x64.taut"]
    emit_rv64 = sources["mod_asm/emit_rv64.taut"]
    bridge_src = sources["mod_asm/obj_bridge.taut"]
    tgt_a64 = sources["target/aarch64/aarch64.taut"]
    tgt_a64_isa = sources["target/aarch64/aarch64_isa.taut"]
    tgt_a64_mem = sources["target/aarch64/aarch64_isa_mem.taut"]
    tgt_a64_ext = sources["target/aarch64/ext_tier1.taut"]
    tgt_x64 = sources["target/x86_64/x86_64.taut"]
    tgt_rv32 = sources["target/riscv32/riscv32.taut"]

    # 1. AArch64 production bodies
    fn_addsub_ext = _extract_fn_body(emit_a64, "a64_enc_addsub_ext_reg", "mod_asm/emit_a64.taut")
    fn_orn = _extract_fn_body(emit_a64, "a64_enc_orn_shifted", "mod_asm/emit_a64.taut")
    fn_u16 = _extract_fn_body(emit_a64, "a64_check_uimm16_bounds", "mod_asm/emit_a64.taut")
    fn_sh = _extract_fn_body(emit_a64, "a64_check_shift_bounds", "mod_asm/emit_a64.taut")
    fn_addsub_val = _extract_fn_body(emit_a64, "a64_validate_addsub_imm", "mod_asm/emit_a64.taut")
    fn_mov_w = _extract_fn_body(emit_a64, "a64_check_mov_imm_width", "mod_asm/emit_a64.taut")
    fn_bank_zr = _extract_fn_body(regs_src, "a64_bank_is_gpr_or_zr", "asm_parse/regs.taut")
    fn_bank_sp = _extract_fn_body(regs_src, "a64_bank_is_gpr_or_sp", "asm_parse/regs.taut")
    fn_mov_banks = _extract_fn_body(regs_src, "a64_mov_reg_banks_valid", "asm_parse/regs.taut")
    fn_addsub_banks = _extract_fn_body(regs_src, "a64_addsub_imm_banks_valid", "asm_parse/regs.taut")
    fn_log_banks = _extract_fn_body(regs_src, "a64_logical_imm_banks_valid", "asm_parse/regs.taut")

    fn_svc = _extract_fn_body(tgt_a64, "enc_svc", "target/aarch64/aarch64.taut")
    fn_b = _extract_fn_body(tgt_a64, "enc_b", "target/aarch64/aarch64.taut")
    fn_ldaddal = _extract_fn_body(tgt_a64, "enc_ldaddal_x", "target/aarch64/aarch64.taut")
    fn_casal = _extract_fn_body(tgt_a64, "enc_casal_x", "target/aarch64/aarch64.taut")
    fn_tbz = _extract_fn_body(tgt_a64_ext, "enc_tbz_x", "target/aarch64/ext_tier1.taut")

    def _pack_bits_const(body: str, label: str) -> int:
        m = re.search(r"pack_bits\[UInt32\]\(([^)]+)\)", body)
        if not m:
            raise RuntimeError(f"[PROD_EXTRACT FAIL] missing pack_bits[UInt32] in {label}")
        val = 0
        for part in m.group(1).split(","):
            part = part.strip()
            fm = re.fullmatch(r"(\d+)(?:\.\.(\d+))?:\s*(.+)", part)
            if not fm:
                raise RuntimeError(f"[PROD_EXTRACT FAIL] malformed pack_bits field {part!r} in {label}")
            hi = int(fm.group(1))
            lo = int(fm.group(2)) if fm.group(2) is not None else hi
            expr = fm.group(3).strip()
            if re.fullmatch(r"0x[0-9a-fA-F]+|\d+", expr):
                val |= int(expr, 0) << lo
        return val

    a64_orr_base = _pack_bits_const(_extract_fn_body(tgt_a64_isa, "enc_orr_x", "target/aarch64/aarch64_isa.taut"), "enc_orr_x") & 0x7FFFFFFF
    a64_add_imm_w = _pack_bits_const(_extract_fn_body(tgt_a64_isa, "enc_add_imm_w", "target/aarch64/aarch64_isa.taut"), "enc_add_imm_w")
    a64_movz_base = _pack_bits_const(_extract_fn_body(tgt_a64_isa, "enc_movz_x", "target/aarch64/aarch64_isa.taut"), "enc_movz_x") & 0x1FFFFFFF
    a64_cbz_x = _pack_bits_const(_extract_fn_body(tgt_a64_isa, "enc_cbz_x", "target/aarch64/aarch64_isa.taut"), "enc_cbz_x")
    a64_stp_x = _pack_bits_const(_extract_fn_body(tgt_a64_mem, "enc_stp_off_x", "target/aarch64/aarch64_isa_mem.taut"), "enc_stp_off_x")
    a64_ldr_x = _pack_bits_const(_extract_fn_body(tgt_a64_isa, "enc_ldr_x", "target/aarch64/aarch64_isa.taut"), "enc_ldr_x")
    a64_stlxr_x = _pack_bits_const(_extract_fn_body(tgt_a64_isa, "enc_stlxr_x", "target/aarch64/aarch64_isa.taut"), "enc_stlxr_x")

    a64_addsub_ext_base = _extract_one(fn_addsub_ext, r"\|\s*(0x[0-9a-fA-F]+)", "a64_enc_addsub_ext_reg base")
    a64_orn_base = _extract_one(fn_orn, r"\|\s*(0x[0-9a-fA-F]+)", "a64_enc_orn_shifted base")
    a64_svc_hi11 = _extract_one(fn_svc, r"31\.\.21:\s*(0x[0-9a-fA-F]+|\d+)", "enc_svc[31:21]")
    a64_svc_lo5 = _extract_one(fn_svc, r"4\.\.0:\s*(0x[0-9a-fA-F]+|\d+)", "enc_svc[4:0]")
    a64_b_op6 = _extract_one(fn_b, r"31\.\.26:\s*(0x[0-9a-fA-F]+|\d+)", "enc_b[31:26]")
    a64_tbz_op6 = _extract_one(fn_tbz, r"30\.\.25:\s*(0x[0-9a-fA-F]+|\d+)", "enc_tbz_x[30:25]")
    a64_ldaddal_hi11 = _extract_one(fn_ldaddal, r"31\.\.21:\s*(0x[0-9a-fA-F]+|\d+)", "enc_ldaddal_x[31:21]")
    a64_casal_hi11 = _extract_one(fn_casal, r"31\.\.21:\s*(0x[0-9a-fA-F]+|\d+)", "enc_casal_x[31:21]")
    a64_casal_mid6 = _extract_one(fn_casal, r"15\.\.10:\s*(0x[0-9a-fA-F]+|\d+)", "enc_casal_x[15:10]")

    a64_uimm16_min = _extract_one(fn_u16, r"v\s*>=\s*(-?\d+)", "a64_check_uimm16_bounds min")
    a64_uimm16_max = _extract_one(fn_u16, r"v\s*<=\s*(-?\d+)", "a64_check_uimm16_bounds max")
    a64_shift64_max = _extract_one(fn_sh, r"if\s+is64\s*\{\s*sh\s*>=\s*0\s*&&\s*sh\s*<=\s*(\d+)", "a64 shift64 max")
    a64_shift32_max = _extract_one(fn_sh, r"else\s*\{\s*sh\s*>=\s*0\s*&&\s*sh\s*<=\s*(\d+)", "a64 shift32 max")
    a64_addsub_imm12_max = _extract_one(fn_addsub_val, r"iv\s*>=\s*0\s*&&\s*iv\s*<=\s*(\d+)", "a64_validate_addsub_imm max")
    a64_mov32_min = _extract_one(fn_mov_w, r"v\s*>=\s*(-?\d+)", "a64_check_mov_imm_width min")
    a64_mov32_max = _extract_one(fn_mov_w, r"v\s*<=\s*(\d+)", "a64_check_mov_imm_width max")
    a64_bank_gpr_or_zr = _parse_bank_set(fn_bank_zr, "bank", "a64_bank_is_gpr_or_zr")
    a64_bank_gpr_or_sp = _parse_bank_set(fn_bank_sp, "bank", "a64_bank_is_gpr_or_sp")
    (
        a64_mov_d_banks,
        a64_mov_s_banks,
        a64_mov_forbids_sp_zr,
        a64_mov_forbids_zr_sp,
        a64_mov_trailing_ret,
    ) = _parse_mov_banks_fn(fn_mov_banks)
    as_rn, as_fd, as_nfd = _parse_a64_bank_fn(fn_addsub_banks, "a64_addsub_imm_banks_valid")
    lg_rn, lg_fd, lg_nfd = _parse_a64_bank_fn(fn_log_banks, "a64_logical_imm_banks_valid")

    # 2. x86_64 production bodies
    fn_rex = _extract_fn_body(tgt_x64, "x64_rex", "target/x86_64/x86_64.taut")
    fn_modrm = _extract_fn_body(tgt_x64, "x64_modrm", "target/x86_64/x86_64.taut")
    fn_sib = _extract_fn_body(tgt_x64, "x64_sib", "target/x86_64/x86_64.taut")
    fn_vex1 = _extract_fn_body(tgt_x64, "x64_vex3_b1", "target/x86_64/x86_64.taut")
    fn_vex2 = _extract_fn_body(tgt_x64, "x64_vex3_b2", "target/x86_64/x86_64.taut")
    fn_vpaddd = _extract_fn_body(tgt_x64, "x64_emit_vpaddd_ymm", "target/x86_64/x86_64.taut")
    fn_sib_val = _extract_fn_body(emit_x64, "x64_check_sib_valid", "mod_asm/emit_x64.taut")
    fn_simm32 = _extract_fn_body(emit_x64, "x64_check_simm32_bounds", "mod_asm/emit_x64.taut")
    fn_imm_w = _extract_fn_body(emit_x64, "x64_check_imm_width_bounds", "mod_asm/emit_x64.taut")
    fn_sh8 = _extract_fn_body(emit_x64, "x64_check_shift_imm8_bounds", "mod_asm/emit_x64.taut")
    fn_lockable = _extract_fn_body(emit_x64, "x64_is_lockable_inst", "mod_asm/emit_x64.taut")
    assert "7..6: mod2" in fn_modrm and "5..3: reg3" in fn_modrm and "2..0: rm3" in fn_modrm
    assert "7..6: scale2" in fn_sib and "5..3: idx3" in fn_sib and "2..0: base3" in fn_sib
    assert "7: r" in fn_vex1 and "6: x" in fn_vex1 and "5: b" in fn_vex1 and "4..0: mmmmm" in fn_vex1
    assert "7: w" in fn_vex2 and "6..3: vvvv" in fn_vex2 and "2: l" in fn_vex2 and "1..0: pp" in fn_vex2

    x64_rex_hi4 = _extract_one(fn_rex, r"7\.\.4:\s*(0x[0-9a-fA-F]+|\d+)", "x64_rex[7:4]")
    x64_vex3_lead = _extract_one(fn_vpaddd, r"code\.push\((0x[0-9a-fA-F]+)u8\)", "x64_emit_vpaddd_ymm VEX3 lead")
    x64_simm32_min = _extract_one(fn_simm32, r"v\s*>=\s*(-?\d+)", "x64_check_simm32_bounds min")
    x64_simm32_max = _extract_one(fn_simm32, r"v\s*<=\s*(-?\d+)", "x64_check_simm32_bounds max")
    (
        x64_imm8_min,
        x64_imm8_max,
        x64_imm16_min,
        x64_imm16_max,
        x64_imm32_min,
        x64_imm32_max,
        x64_imm_w8_uses_simm32,
        x64_imm_invalid_w_ok,
    ) = _parse_x64_imm_width_bounds(fn_imm_w)
    x64_shift8_max = _extract_one(fn_sh8, r"v\s*<=\s*(\d+)", "x64_check_shift_imm8_bounds max")
    x64_sib_allow_rsp = "idx_reg == 4" not in fn_sib_val
    x64_lock_requires_mem = bool(re.search(r"ops\[0\]\.kind\s*!=\s*AsmOpKind\.Mem\s*\{\s*return\s+false\s*\}", fn_lockable))
    m_lock_arm = re.search(r"match\s+mn\s*\{(.*?)=>\s*true", fn_lockable, re.S)
    x64_lockable_ops = frozenset(re.findall(r'"([a-z0-9_.]+)"', m_lock_arm.group(1))) if m_lock_arm else frozenset()

    # 3. RISC-V 64 production bodies (INCLUDING live-parsed S/B/J bit-scattering slices & `rv64_require_reg`!)
    fn_rv_r = _extract_fn_body(tgt_rv32, "enc_r", "target/riscv32/riscv32.taut")
    fn_rv_i = _extract_fn_body(tgt_rv32, "enc_i", "target/riscv32/riscv32.taut")
    fn_rv_s = _extract_fn_body(tgt_rv32, "enc_s", "target/riscv32/riscv32.taut")
    fn_rv_b = _extract_fn_body(tgt_rv32, "enc_b", "target/riscv32/riscv32.taut")
    fn_rv_u = _extract_fn_body(tgt_rv32, "enc_u", "target/riscv32/riscv32.taut")
    fn_rv_j = _extract_fn_body(tgt_rv32, "enc_j", "target/riscv32/riscv32.taut")
    assert "31..25: funct7" in fn_rv_r and "6..0: opcode" in fn_rv_r
    assert "31..20: imm12 & 4095" in fn_rv_i and "6..0: opcode" in fn_rv_i
    assert "31..12: imm20" in fn_rv_u

    rv64_b_opcode = _extract_one(fn_rv_b, r"6\.\.0:\s*(0x[0-9a-fA-F]+|\d+)", "enc_b opcode")
    rv64_j_opcode = _extract_one(fn_rv_j, r"6\.\.0:\s*(0x[0-9a-fA-F]+|\d+)", "enc_j opcode")
    rv64_s_umask = _parse_u_mask(fn_rv_s, "enc_s", "imm12")
    rv64_b_umask = _parse_u_mask(fn_rv_b, "enc_b", "imm_bytes")
    rv64_j_umask = _parse_u_mask(fn_rv_j, "enc_j", "imm_bytes")
    rv64_s_slices = _parse_pack_bits_u_slices(fn_rv_s, "enc_s")
    rv64_b_slices = _parse_pack_bits_u_slices(fn_rv_b, "enc_b")
    rv64_j_slices = _parse_pack_bits_u_slices(fn_rv_j, "enc_j")

    fn_rv_i12 = _extract_fn_body(emit_rv64, "rv64_check_imm12_bounds", "mod_asm/emit_rv64.taut")
    fn_rv_u20 = _extract_fn_body(emit_rv64, "rv64_check_uimm20_bounds", "mod_asm/emit_rv64.taut")
    fn_rv_u5 = _extract_fn_body(emit_rv64, "rv64_check_uimm5_bounds", "mod_asm/emit_rv64.taut")
    fn_rv_sh = _extract_fn_body(emit_rv64, "rv64_check_shamt_bounds", "mod_asm/emit_rv64.taut")
    fn_rv_req = _extract_fn_body(emit_rv64, "rv64_require_reg", "mod_asm/emit_rv64.taut")
    rv64_imm12_min = _extract_one(fn_rv_i12, r"v\s*>=\s*(-?\d+)", "rv64_check_imm12_bounds min")
    rv64_imm12_max = _extract_one(fn_rv_i12, r"v\s*<=\s*(-?\d+)", "rv64_check_imm12_bounds max")
    rv64_uimm20_max = _extract_one(fn_rv_u20, r"v\s*<=\s*(\d+)", "rv64_check_uimm20_bounds max")
    rv64_uimm5_max = _extract_one(fn_rv_u5, r"v\s*<=\s*(\d+)", "rv64_check_uimm5_bounds max")
    rv64_shamt64_max = _extract_one(fn_rv_sh, r"if\s+is64\s*\{\s*v\s*>=\s*0\s*&&\s*v\s*<=\s*(\d+)", "rv64 shamt64 max")
    rv64_shamt32_max = _extract_one(fn_rv_sh, r"else\s*\{\s*v\s*>=\s*0\s*&&\s*v\s*<=\s*(\d+)", "rv64 shamt32 max")
    rv64_req_checks_kind = "op.kind != AsmOpKind.Reg" in fn_rv_req
    rv64_req_checks_valid = "!op.reg.is_valid()" in fn_rv_req
    rv64_req_checks_gpr_bank = "op.reg_bank != REG_BANK_GPR" in fn_rv_req
    rv64_req_reg_min = _extract_one(fn_rv_req, r"r\s*<\s*(-?\d+)", "rv64_require_reg min")
    rv64_req_reg_max = _extract_one(fn_rv_req, r"r\s*>\s*(-?\d+)", "rv64_require_reg max")

    # 4. Two-pass size check: strictly parse BOTH mismatch AND match return outcomes from BOTH production verifiers!
    fn_p2_item = _extract_fn_body(bridge_src, "asm_verify_pass2_item_len", "mod_asm/obj_bridge.taut")
    fn_p2_sec = _extract_fn_body(bridge_src, "asm_verify_pass2_sec_len", "mod_asm/obj_bridge.taut")
    item_mis_ok, item_mat_ok = _parse_two_pass_fn_outcomes(fn_p2_item, "pred_len", "actual_len", "asm_verify_pass2_item_len")
    sec_mis_ok, sec_mat_ok = _parse_two_pass_fn_outcomes(fn_p2_sec, "pass1_len", "pass2_len", "asm_verify_pass2_sec_len")
    two_pass_mismatch_ok = item_mis_ok or sec_mis_ok
    two_pass_match_ok = item_mat_ok and sec_mat_ok

    return ProdSpec(
        a64_orr_base=a64_orr_base,
        a64_add_imm_base=a64_add_imm_w,
        a64_addsub_ext_base=a64_addsub_ext_base,
        a64_orn_base=a64_orn_base,
        a64_movz_base=a64_movz_base,
        a64_svc_hi11=a64_svc_hi11,
        a64_svc_lo5=a64_svc_lo5,
        a64_b_op6=a64_b_op6,
        a64_cbz_base=a64_cbz_x,
        a64_tbz_op6=a64_tbz_op6,
        a64_stp_base=a64_stp_x,
        a64_ldr_base=a64_ldr_x,
        a64_ldaddal_hi11=a64_ldaddal_hi11,
        a64_casal_hi11=a64_casal_hi11,
        a64_casal_mid6=a64_casal_mid6,
        a64_stlxr_base=a64_stlxr_x,
        a64_uimm16_min=a64_uimm16_min,
        a64_uimm16_max=a64_uimm16_max,
        a64_addsub_imm12_max=a64_addsub_imm12_max,
        a64_mov32_min=a64_mov32_min,
        a64_mov32_max=a64_mov32_max,
        a64_shift64_max=a64_shift64_max,
        a64_shift32_max=a64_shift32_max,
        a64_bank_gpr_or_zr=a64_bank_gpr_or_zr,
        a64_bank_gpr_or_sp=a64_bank_gpr_or_sp,
        a64_mov_d_banks=a64_mov_d_banks,
        a64_mov_s_banks=a64_mov_s_banks,
        a64_mov_forbids_sp_zr=a64_mov_forbids_sp_zr,
        a64_mov_forbids_zr_sp=a64_mov_forbids_zr_sp,
        a64_mov_trailing_ret=a64_mov_trailing_ret,
        a64_addsub_rn_pred=as_rn,
        a64_addsub_flag_dst=as_fd,
        a64_addsub_noflag_dst=as_nfd,
        a64_logical_rn_pred=lg_rn,
        a64_logical_flag_dst=lg_fd,
        a64_logical_noflag_dst=lg_nfd,
        x64_rex_hi4=x64_rex_hi4,
        x64_vex3_lead=x64_vex3_lead,
        x64_simm32_min=x64_simm32_min,
        x64_simm32_max=x64_simm32_max,
        x64_imm8_min=x64_imm8_min,
        x64_imm8_max=x64_imm8_max,
        x64_imm16_min=x64_imm16_min,
        x64_imm16_max=x64_imm16_max,
        x64_imm32_min=x64_imm32_min,
        x64_imm32_max=x64_imm32_max,
        x64_imm_w8_uses_simm32=x64_imm_w8_uses_simm32,
        x64_imm_invalid_w_ok=x64_imm_invalid_w_ok,
        x64_shift8_max=x64_shift8_max,
        x64_sib_allow_rsp=x64_sib_allow_rsp,
        x64_lock_requires_mem=x64_lock_requires_mem,
        x64_lockable_ops=x64_lockable_ops,
        rv64_b_opcode=rv64_b_opcode,
        rv64_j_opcode=rv64_j_opcode,
        rv64_s_umask=rv64_s_umask,
        rv64_b_umask=rv64_b_umask,
        rv64_j_umask=rv64_j_umask,
        rv64_s_slices=rv64_s_slices,
        rv64_b_slices=rv64_b_slices,
        rv64_j_slices=rv64_j_slices,
        rv64_imm12_min=rv64_imm12_min,
        rv64_imm12_max=rv64_imm12_max,
        rv64_uimm20_max=rv64_uimm20_max,
        rv64_uimm5_max=rv64_uimm5_max,
        rv64_shamt64_max=rv64_shamt64_max,
        rv64_shamt32_max=rv64_shamt32_max,
        rv64_req_checks_kind=rv64_req_checks_kind,
        rv64_req_checks_valid=rv64_req_checks_valid,
        rv64_req_checks_gpr_bank=rv64_req_checks_gpr_bank,
        rv64_req_reg_min=rv64_req_reg_min,
        rv64_req_reg_max=rv64_req_reg_max,
        two_pass_mismatch_ok=two_pass_mismatch_ok,
        two_pass_match_ok=two_pass_match_ok,
    )


def extract_production_spec(repo_root: str) -> ProdSpec:
    return extract_production_spec_from_sources(load_production_sources(repo_root))


def _bank_set_smt(banks: FrozenSet[int], var: str) -> str:
    if not banks:
        return "false"
    terms = [f"(= {var} {bv(b, 3)})" for b in sorted(banks)]
    return terms[0] if len(terms) == 1 else "(or " + " ".join(terms) + ")"


def _bank_pred_smt(kind: str, var: str) -> str:
    if kind == "gpr_or_sp":
        return f"(prod_is_gpr_or_sp {var})"
    if kind == "gpr_or_zr":
        return f"(prod_is_gpr_or_zr {var})"
    return "false"


def _emit_u_slice_fields(src_var: str, src_bits: int, umask: int, arms: Tuple[BitSliceArm, ...]) -> List[str]:
    """Translate live-parsed `let u = imm & umask` + `pack_bits` arms into exact 32-bit SMT BV fields."""
    fields: List[str] = []
    u32 = f"(bvand {zext(src_var, 32 - src_bits)} {bv(umask, 32)})"
    for arm in arms:
        dst_w = arm.dst_hi - arm.dst_lo + 1
        dst_mask = (1 << dst_w) - 1
        shifted = f"(bvlshr {u32} {bv(arm.src_shift, 32)})" if arm.src_shift else u32
        masked = f"(bvand {shifted} {bv(arm.src_mask & dst_mask, 32)})"
        fields.append(shl32(masked, arm.dst_lo))
    return fields


# =========================================================================
# 1. AArch64 (`mod_asm/emit_a64.taut`, `asm_parse/regs.taut`) Obligations
# =========================================================================

def build_a64_obligations(spec: ProdSpec) -> List[Tuple[str, str]]:
    obs: List[Tuple[str, str]] = []
    f_sf = shl32(zext("sf", 31), 31)
    f_rm = shl32(zext("rm", 27), 16)
    f_rn = shl32(zext("rn", 27), 5)
    f_rd = zext("rd", 27)
    f_op1 = shl32(zext("op", 31), 30)
    f_s1 = shl32(zext("sflag", 31), 29)
    f_imm16 = shl32(zext("imm16", 16), 5)

    # 1. `mov xD, xzr` / `mov wD, wzr` / `mov xD, xS` (`orr rd, xzr, rm`) + exact fixed opcode [30:21] == 0x150
    f_op = bv(spec.a64_orr_base | (31 << 5), 32)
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
(assert (not (and
    {disj_orr}
    (= {extr(31, 31, 'w')} sf)
    (= {extr(30, 21, 'w')} {bv(0x150, 10)})
    (= {extr(20, 16, 'w')} rm)
    (= {extr(15, 10, 'w')} {bv(0, 6)})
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

    # 2. `mov xD, sp` / `mov sp, xS` (`add rd, rn, #0`) + exact fixed opcode [30:22] == 0x044
    f_add_op = bv(spec.a64_add_imm_base, 32)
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
    (= {extr(30, 22, 'w')} {bv(0x044, 9)})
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

    # 3. ARM64 register-bank separation: FULL body parsing of `a64_bank_is_gpr_or_{zr,sp}`,
    #    `a64_mov_reg_banks_valid` (including trailing return!), `a64_addsub_imm_banks_valid`, and `a64_logical_imm_banks_valid`!
    prod_mov_body = (
        f"(and {_bank_set_smt(spec.a64_mov_d_banks, 'd')} {_bank_set_smt(spec.a64_mov_s_banks, 's')} "
        f"{f'(not (and (= d {bv(1, 3)}) (= s {bv(2, 3)})))' if spec.a64_mov_forbids_sp_zr else 'true'} "
        f"{f'(not (and (= d {bv(2, 3)}) (= s {bv(1, 3)})))' if spec.a64_mov_forbids_zr_sp else 'true'} "
        f"{'true' if spec.a64_mov_trailing_ret else 'false'})"
    )
    prod_as = (
        f"(and {_bank_pred_smt(spec.a64_addsub_rn_pred, 'n')} "
        f"(ite (= sf {bv(1, 1)}) {_bank_pred_smt(spec.a64_addsub_flag_dst, 'd')} {_bank_pred_smt(spec.a64_addsub_noflag_dst, 'd')}))"
    )
    prod_lg = (
        f"(and {_bank_pred_smt(spec.a64_logical_rn_pred, 'n')} "
        f"(ite (= sf {bv(1, 1)}) {_bank_pred_smt(spec.a64_logical_flag_dst, 'd')} {_bank_pred_smt(spec.a64_logical_noflag_dst, 'd')}))"
    )
    obs.append((
        "a64_reg_bank_separation",
        f"""(set-logic QF_BV)
(declare-const dst (_ BitVec 3))
(declare-const src (_ BitVec 3))
(declare-const set_flags (_ BitVec 1))
; Production helper bodies parsed directly from `asm_parse/regs.taut`:
(define-fun prod_is_gpr_or_zr ((b (_ BitVec 3))) Bool {_bank_set_smt(spec.a64_bank_gpr_or_zr, 'b')})
(define-fun prod_is_gpr_or_sp ((b (_ BitVec 3))) Bool {_bank_set_smt(spec.a64_bank_gpr_or_sp, 'b')})
; Independent ARMv8 ISA bank specifications:
(define-fun spec_is_gpr_or_zr ((b (_ BitVec 3))) Bool (or (= b {bv(0, 3)}) (= b {bv(2, 3)})))
(define-fun spec_is_gpr_or_sp ((b (_ BitVec 3))) Bool (or (= b {bv(0, 3)}) (= b {bv(1, 3)})))
(define-fun prod_mov_ok ((d (_ BitVec 3)) (s (_ BitVec 3))) Bool {prod_mov_body})
(define-fun spec_mov_ok ((d (_ BitVec 3)) (s (_ BitVec 3))) Bool
    (or (and (spec_is_gpr_or_sp d) (spec_is_gpr_or_sp s))
        (and (spec_is_gpr_or_zr d) (spec_is_gpr_or_zr s))))
(define-fun prod_addsub_ok ((d (_ BitVec 3)) (n (_ BitVec 3)) (sf (_ BitVec 1))) Bool {prod_as})
(define-fun spec_addsub_ok ((d (_ BitVec 3)) (n (_ BitVec 3)) (sf (_ BitVec 1))) Bool
    (and (spec_is_gpr_or_sp n) (ite (= sf {bv(1, 1)}) (spec_is_gpr_or_zr d) (spec_is_gpr_or_sp d))))
(define-fun prod_logical_ok ((d (_ BitVec 3)) (n (_ BitVec 3)) (sf (_ BitVec 1))) Bool {prod_lg})
(define-fun spec_logical_ok ((d (_ BitVec 3)) (n (_ BitVec 3)) (sf (_ BitVec 1))) Bool
    (and (spec_is_gpr_or_zr n) (ite (= sf {bv(1, 1)}) (spec_is_gpr_or_zr d) (spec_is_gpr_or_sp d))))
(assert (not (and
    ; Full bi-directional iff over ALL (dst, src, set_flags) — rules out both over-permissive AND always-reject!
    (= (prod_mov_ok dst src) (spec_mov_ok dst src))
    (= (prod_addsub_ok dst src set_flags) (spec_addsub_ok dst src set_flags))
    (= (prod_logical_ok dst src set_flags) (spec_logical_ok dst src set_flags))
)))
(check-sat)
""",
    ))

    # 4. AArch64 `add`/`sub`/`adds`/`subs` immediate over UNRESTRICTED 64-bit `iv` (`iff` accept + reject)
    f_sh12 = shl32(zext("lsl12", 31), 22)
    f_imm12 = shl32(zext("imm12", 20), 10)
    w_as_imm = bvor_all([f_sf, f_op1, f_s1, f_add_op, f_sh12, f_imm12, f_rn, f_rd])
    disj_as_imm = pairwise_disjoint([f_sf, f_op1, f_s1, f_add_op, f_sh12, f_imm12, f_rn, f_rd])
    obs.append((
        "a64_addsub_imm_unrestricted_iff",
        f"""(set-logic QF_BV)
(declare-const sf (_ BitVec 1))
(declare-const op (_ BitVec 1))
(declare-const sflag (_ BitVec 1))
(declare-const rn (_ BitVec 5))
(declare-const rd (_ BitVec 5))
(declare-const iv (_ BitVec 64))
(define-fun prod_accept ((x (_ BitVec 64))) Bool
    (or (and (bvsge x {bv(0, 64)}) (bvsle x {bv(spec.a64_addsub_imm12_max, 64)}))
        (and (bvsge x {bv(0, 64)}) (bvsle x {bv(16773120, 64)}) (= (bvand x {bv(4095, 64)}) {bv(0, 64)}))))
(define-fun isa_repr ((x (_ BitVec 64))) Bool
    (or (and (bvsge x {bv(0, 64)}) (bvsle x {bv(4095, 64)}))
        (and (bvsge x {bv(0, 64)}) (bvsle x {bv(16773120, 64)}) (= (bvand x {bv(4095, 64)}) {bv(0, 64)}))))
(declare-const lsl12 (_ BitVec 1))
(declare-const imm12 (_ BitVec 12))
(assert (= lsl12 (ite (bvsle iv {bv(spec.a64_addsub_imm12_max, 64)}) {bv(0, 1)} {bv(1, 1)})))
(assert (= imm12 (ite (bvsle iv {bv(spec.a64_addsub_imm12_max, 64)}) {extr(11, 0, 'iv')} {extr(23, 12, 'iv')})))
(declare-const w (_ BitVec 32))
(assert (= w {w_as_imm}))
(define-fun decoded_iv () (_ BitVec 64)
    (ite (= {extr(22, 22, 'w')} {bv(1, 1)})
         (bvshl {zext(extr(21, 10, 'w'), 52)} {bv(12, 64)})
         {zext(extr(21, 10, 'w'), 52)}))
(assert (not (and
    (= (prod_accept iv) (isa_repr iv))
    (=> (prod_accept iv) (and
        {disj_as_imm}
        (= {extr(31, 31, 'w')} sf)
        (= {extr(30, 30, 'w')} op)
        (= {extr(29, 29, 'w')} sflag)
        (= {extr(28, 23, 'w')} {bv(0x22, 6)})
        (= {extr(22, 22, 'w')} lsl12)
        (= {extr(21, 10, 'w')} imm12)
        (= {extr(9, 5, 'w')} rn)
        (= {extr(4, 0, 'w')} rd)
        (= decoded_iv iv)))
)))
(check-sat)
""",
    ))

    # 5. AArch64 `mov wD, #imm` width validator over UNRESTRICTED 64-bit `v`
    obs.append((
        "a64_mov_imm_width_unrestricted_iff",
        f"""(set-logic QF_BV)
(declare-const v (_ BitVec 64))
(define-fun prod_ok32 ((x (_ BitVec 64))) Bool
    (and (bvsge x {bv(spec.a64_mov32_min, 64)}) (bvsle x {bv(spec.a64_mov32_max, 64)})))
(define-fun isa_repr32 ((x (_ BitVec 64))) Bool
    (or (= {sext(extr(31, 0, 'x'), 32)} x) (= {zext(extr(31, 0, 'x'), 32)} x)))
(assert (not (and
    (= (prod_ok32 v) (isa_repr32 v))
    (not (prod_ok32 {bv(0x100000000, 64)}))
    (not (prod_ok32 {bv(-2147483649, 64)}))
)))
(check-sat)
""",
    ))

    # 6. Dedicated obligation for `mod_asm/emit_a64.taut::a64_check_shift_bounds` (unrestricted `sh`, `is64`)
    obs.append((
        "a64_shift_bounds_unrestricted_iff",
        f"""(set-logic QF_BV)
(declare-const sh (_ BitVec 64))
(declare-const is64 Bool)
(define-fun prod_shift_ok ((s (_ BitVec 64)) (w64 Bool)) Bool
    (ite w64
         (and (bvsge s {bv(0, 64)}) (bvsle s {bv(spec.a64_shift64_max, 64)}))
         (and (bvsge s {bv(0, 64)}) (bvsle s {bv(spec.a64_shift32_max, 64)}))))
(define-fun isa_shift_repr ((s (_ BitVec 64)) (w64 Bool)) Bool
    (ite w64
         (= {zext(extr(5, 0, 's'), 58)} s)
         (= {zext(extr(4, 0, 's'), 59)} s)))
(assert (not (and
    (= (prod_shift_ok sh is64) (isa_shift_repr sh is64))
    (not (prod_shift_ok {bv(64, 64)} true))
    (not (prod_shift_ok {bv(32, 64)} false))
    (not (prod_shift_ok {bv(-1, 64)} true))
)))
(check-sat)
""",
    ))

    # 7. AArch64 extended-register `add`/`sub`/`adds`/`subs` + exact fixed opcode [28:21] == 0x59
    f_ext_fix = bv(spec.a64_addsub_ext_base, 32)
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
    (= {extr(28, 21, 'w')} {bv(0x59, 8)})
    (= {extr(20, 16, 'w')} rm)
    (= {extr(15, 13, 'w')} opt)
    (= {extr(12, 10, 'w')} imm3)
    (= {extr(9, 5, 'w')} rn)
    (= {extr(4, 0, 'w')} rd)
)))
(check-sat)
""",
    ))

    # 8. AArch64 `orn`/`mvn` shifted-register + exact fixed opcode [30:21] == 0x151!
    f_orn_fix = bv(spec.a64_orn_base, 32)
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
    (= {extr(30, 21, 'w')} {bv(0x151, 10)})
    (= {extr(20, 16, 'w')} rm)
    (= {extr(15, 10, 'w')} sh6)
    (= {extr(9, 5, 'w')} rn)
    (= {extr(4, 0, 'w')} rd)
)))
(check-sat)
""",
    ))

    # 9. AArch64 `movz`/`movk`/`movn` wide immediate + fixed opcode [28:23] == 0x25
    f_mw_opc = shl32(zext("opc2", 30), 29)
    f_mw_fix = bv(spec.a64_movz_base, 32)
    f_hw = shl32(zext("hw", 30), 21)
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
    (= {extr(28, 23, 'w')} {bv(0x25, 6)})
    (= {extr(22, 21, 'w')} hw)
    (= {extr(20, 5, 'w')} imm16)
    (= {extr(4, 0, 'w')} rd)
)))
(check-sat)
""",
    ))

    # 10. AArch64 `svc` over UNRESTRICTED 64-bit `iv`: `prod_accept(iv) <=> (0 <= iv <= 65535 && roundtrip)`!
    f_svc_fix = bv((spec.a64_svc_hi11 << 21) | spec.a64_svc_lo5, 32)
    w_svc = bvor_all([f_svc_fix, f_imm16])
    disj_svc = pairwise_disjoint([f_svc_fix, f_imm16])
    obs.append((
        "a64_svc_uimm16_unrestricted_iff",
        f"""(set-logic QF_BV)
(declare-const iv (_ BitVec 64))
(define-fun prod_accept ((x (_ BitVec 64))) Bool
    (and (bvsge x {bv(spec.a64_uimm16_min, 64)}) (bvsle x {bv(spec.a64_uimm16_max, 64)})))
(define-fun isa_repr ((x (_ BitVec 64))) Bool
    (= {zext(extr(15, 0, 'x'), 48)} x))
(declare-const imm16 (_ BitVec 16))
(assert (= imm16 {extr(15, 0, 'iv')}))
(declare-const w (_ BitVec 32))
(assert (= w {w_svc}))
(assert (not (and
    (= (prod_accept iv) (isa_repr iv))
    (=> (prod_accept iv) (and
        {disj_svc}
        (= {extr(31, 21, 'w')} {bv(0x6A0, 11)})
        (= {extr(4, 0, 'w')} {bv(1, 5)})
        (= {zext(extr(20, 5, 'w'), 48)} iv)))
)))
(check-sat)
""",
    ))

    # 11. AArch64 PC-relative branches (`b`, `cbz`, `tbz`) over UNRESTRICTED 64-bit deltas
    f_b_fix = bv(spec.a64_b_op6 << 26, 32)
    f_imm26 = zext("imm26", 6)
    w_b = bvor_all([f_b_fix, f_imm26])
    f_cbz_fix = bv(spec.a64_cbz_base, 32)
    f_imm19 = shl32(zext("imm19", 13), 5)
    w_cbz = bvor_all([f_cbz_fix, f_imm19, f_rd])
    f_tbz_fix = bv(spec.a64_tbz_op6 << 25, 32)
    f_b5 = shl32(zext("b5", 31), 31)
    f_b40 = shl32(zext("b40", 27), 19)
    f_imm14 = shl32(zext("imm14", 18), 5)
    w_tbz = bvor_all([f_tbz_fix, f_b5, f_b40, f_imm14, f_rd])
    obs.append((
        "a64_branch_imm_unrestricted_iff",
        f"""(set-logic QF_BV)
(declare-const d26 (_ BitVec 64))
(declare-const d19 (_ BitVec 64))
(declare-const d14 (_ BitVec 64))
(declare-const rd (_ BitVec 5))
(declare-const b5 (_ BitVec 1))
(declare-const b40 (_ BitVec 5))
(define-fun ok26 ((d (_ BitVec 64))) Bool
    (and (bvsge d {bv(-(1 << 27), 64)}) (bvsle d {bv((1 << 27) - 4, 64)}) (= (bvand d {bv(3, 64)}) {bv(0, 64)})))
(define-fun ok19 ((d (_ BitVec 64))) Bool
    (and (bvsge d {bv(-(1 << 20), 64)}) (bvsle d {bv((1 << 20) - 4, 64)}) (= (bvand d {bv(3, 64)}) {bv(0, 64)})))
(define-fun ok14 ((d (_ BitVec 64))) Bool
    (and (bvsge d {bv(-(1 << 15), 64)}) (bvsle d {bv((1 << 15) - 4, 64)}) (= (bvand d {bv(3, 64)}) {bv(0, 64)})))
(declare-const imm26 (_ BitVec 26))
(declare-const imm19 (_ BitVec 19))
(declare-const imm14 (_ BitVec 14))
(assert (= imm26 {extr(27, 2, 'd26')}))
(assert (= imm19 {extr(20, 2, 'd19')}))
(assert (= imm14 {extr(15, 2, 'd14')}))
(declare-const wb (_ BitVec 32))
(declare-const wcbz (_ BitVec 32))
(declare-const wtbz (_ BitVec 32))
(assert (= wb {w_b}))
(assert (= wcbz {w_cbz}))
(assert (= wtbz {w_tbz}))
(assert (not (and
    (= (ok26 d26) (= (bvshl {sext(extr(25, 0, 'wb'), 38)} {bv(2, 64)}) d26))
    (= (ok19 d19) (= (bvshl {sext(extr(23, 5, 'wcbz'), 45)} {bv(2, 64)}) d19))
    (= (ok14 d14) (= (bvshl {sext(extr(18, 5, 'wtbz'), 50)} {bv(2, 64)}) d14))
    {pairwise_disjoint([f_b_fix, f_imm26])}
    {pairwise_disjoint([f_cbz_fix, f_imm19, f_rd])}
    {pairwise_disjoint([f_tbz_fix, f_b5, f_b40, f_imm14, f_rd])}
    (= {extr(31, 26, 'wb')} {bv(0x05, 6)})
    (= {extr(31, 24, 'wcbz')} {bv(0xB4, 8)})
    (= {extr(30, 24, 'wtbz')} {bv(0x36, 7)})
    (= {extr(4, 0, 'wcbz')} rd)
    (= {extr(31, 31, 'wtbz')} b5)
    (= {extr(23, 19, 'wtbz')} b40)
    (= {extr(4, 0, 'wtbz')} rd)
)))
(check-sat)
""",
    ))

    # 12. AArch64 `stp`/`ldr` over UNRESTRICTED 64-bit offsets
    f_stp_fix = bv(spec.a64_stp_base, 32)
    f_imm7 = shl32(zext("imm7", 25), 15)
    f_rt2 = shl32(zext("rt2", 27), 10)
    w_stp = bvor_all([f_stp_fix, f_imm7, f_rt2, f_rn, f_rd])
    f_ldr_fix = bv(spec.a64_ldr_base, 32)
    w_ldr = bvor_all([f_ldr_fix, f_imm12, f_rn, f_rd])
    obs.append((
        "a64_ldst_pair_and_scaled_unrestricted_iff",
        f"""(set-logic QF_BV)
(declare-const off7 (_ BitVec 64))
(declare-const off12 (_ BitVec 64))
(declare-const rd (_ BitVec 5))
(declare-const rt2 (_ BitVec 5))
(declare-const rn (_ BitVec 5))
(define-fun ok_stp ((o (_ BitVec 64))) Bool
    (and (bvsge o {bv(-512, 64)}) (bvsle o {bv(504, 64)}) (= (bvand o {bv(7, 64)}) {bv(0, 64)})))
(define-fun ok_ldr ((o (_ BitVec 64))) Bool
    (and (bvsge o {bv(0, 64)}) (bvsle o {bv(32760, 64)}) (= (bvand o {bv(7, 64)}) {bv(0, 64)})))
(declare-const imm7 (_ BitVec 7))
(declare-const imm12 (_ BitVec 12))
(assert (= imm7 {extr(9, 3, 'off7')}))
(assert (= imm12 {extr(14, 3, 'off12')}))
(declare-const wstp (_ BitVec 32))
(declare-const wldr (_ BitVec 32))
(assert (= wstp {w_stp}))
(assert (= wldr {w_ldr}))
(assert (not (and
    (= (ok_stp off7) (= (bvshl {sext(extr(21, 15, 'wstp'), 57)} {bv(3, 64)}) off7))
    (= (ok_ldr off12) (= (bvshl {zext(extr(21, 10, 'wldr'), 52)} {bv(3, 64)}) off12))
    {pairwise_disjoint([f_stp_fix, f_imm7, f_rt2, f_rn, f_rd])}
    {pairwise_disjoint([f_ldr_fix, f_imm12, f_rn, f_rd])}
    (= {extr(31, 22, 'wstp')} {bv(0x2A4, 10)})
    (= {extr(31, 22, 'wldr')} {bv(0x3E5, 10)})
    (= {extr(14, 10, 'wstp')} rt2)
    (= {extr(9, 5, 'wstp')} rn)
    (= {extr(4, 0, 'wstp')} rd)
    (= {extr(9, 5, 'wldr')} rn)
    (= {extr(4, 0, 'wldr')} rd)
)))
(check-sat)
""",
    ))

    # 13. AArch64 atomics (`ldaddal`, `casal`, `stlxr`) exact fixed opcodes + round-trip
    f_lse_fix = bv(spec.a64_ldaddal_hi11 << 21, 32)
    f_rs = shl32(zext("rs", 27), 16)
    w_lse = bvor_all([f_lse_fix, f_rs, f_rn, f_rd])
    f_cas_fix = bv((spec.a64_casal_hi11 << 21) | (spec.a64_casal_mid6 << 10), 32)
    w_cas = bvor_all([f_cas_fix, f_rs, f_rn, f_rd])
    f_stlxr_fix = bv(spec.a64_stlxr_base, 32)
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
    (= {extr(31, 21, 'wlse')} {bv(0x7C7, 11)}) (= {extr(15, 10, 'wlse')} {bv(0, 6)})
    (= {extr(31, 21, 'wcas')} {bv(0x647, 11)}) (= {extr(15, 10, 'wcas')} {bv(0x3F, 6)})
    (= {extr(31, 21, 'wstl')} {bv(0x640, 11)}) (= {extr(15, 10, 'wstl')} {bv(0x3F, 6)})
    (= {extr(20, 16, 'wlse')} rs) (= {extr(9, 5, 'wlse')} rn) (= {extr(4, 0, 'wlse')} rd)
    (= {extr(20, 16, 'wcas')} rs) (= {extr(9, 5, 'wcas')} rn) (= {extr(4, 0, 'wcas')} rd)
    (= {extr(20, 16, 'wstl')} rs) (= {extr(9, 5, 'wstl')} rn) (= {extr(4, 0, 'wstl')} rd)
)))
(check-sat)
""",
    ))

    return obs


# =========================================================================
# 2. x86_64 (`mod_asm/emit_x64.taut`, `target/x86_64/x86_64.taut`) Obligations
# =========================================================================

def build_x64_obligations(spec: ProdSpec) -> List[Tuple[str, str]]:
    obs: List[Tuple[str, str]] = []

    # 14. x86_64 SIB validator + REX + ModRM + SIB over UNRESTRICTED `(has_idx, idx, scale)`
    prod_sib_idx_ok = (
        "(and (bvsge idx (_ bv0 6)) (bvsle idx (_ bv15 6)))"
        if spec.x64_sib_allow_rsp
        else "(and (bvsge idx (_ bv0 6)) (bvsle idx (_ bv15 6)) (distinct idx (_ bv4 6)))"
    )
    obs.append((
        "x64_rex_modrm_sib_unrestricted_iff",
        f"""(set-logic QF_BV)
(declare-const has_idx Bool)
(declare-const idx (_ BitVec 6))
(declare-const scale (_ BitVec 6))
(declare-const wbit (_ BitVec 1))
(declare-const reg4 (_ BitVec 4))
(declare-const base4 (_ BitVec 4))
(declare-const mod2 (_ BitVec 2))
(define-fun valid_scale ((s (_ BitVec 6))) Bool
    (or (= s {bv(1, 6)}) (= s {bv(2, 6)}) (= s {bv(4, 6)}) (= s {bv(8, 6)})))
(define-fun prod_sib_ok () Bool
    (and (valid_scale scale) (=> has_idx {prod_sib_idx_ok})))
(define-fun isa_sib_ok () Bool
    (and (valid_scale scale) (=> has_idx (and (bvsge idx {bv(0, 6)}) (bvsle idx {bv(15, 6)}) (distinct idx {bv(4, 6)})))))
(define-fun scale2 () (_ BitVec 2)
    (ite (= scale {bv(1, 6)}) {bv(0, 2)}
    (ite (= scale {bv(2, 6)}) {bv(1, 2)}
    (ite (= scale {bv(4, 6)}) {bv(2, 2)} {bv(3, 2)}))))
(define-fun idx4 () (_ BitVec 4) {extr(3, 0, 'idx')})
(declare-const rex (_ BitVec 8))
(declare-const modrm (_ BitVec 8))
(declare-const sib (_ BitVec 8))
(assert (= rex (bvor (bvor (bvor (bvor {bv(spec.x64_rex_hi4 << 4, 8)}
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
    (= prod_sib_ok isa_sib_ok)
    (=> (and prod_sib_ok has_idx) (and
        (= {extr(7, 4, 'rex')} {bv(4, 4)})
        (= {extr(3, 3, 'rex')} wbit)
        (= {extr(7, 6, 'modrm')} mod2)
        (= {extr(2, 0, 'modrm')} {bv(4, 3)})
        (= {extr(7, 6, 'sib')} scale2)
        (= dec_reg4 reg4)
        (= dec_idx4 idx4)
        (= dec_base4 base4)
        (distinct dec_idx4 {bv(4, 4)})))
)))
(check-sat)
""",
    ))

    # 15. x86_64 `simm32`, FULL `x64_check_imm_width_bounds(v, w)` over FULL 64-bit `w` (`w in {1,2,4,8}` + invalid-width reject!), and `shift_imm8`!
    w8_branch = "(prod_simm32_ok x)" if spec.x64_imm_w8_uses_simm32 else "false"
    invalid_w_branch = "true" if spec.x64_imm_invalid_w_ok else "false"
    obs.append((
        "x64_imm_width_and_shift8_unrestricted_iff",
        f"""(set-logic QF_BV)
(declare-const iv (_ BitVec 64))
(declare-const sh (_ BitVec 64))
(declare-const w (_ BitVec 64))
(define-fun prod_simm32_ok ((x (_ BitVec 64))) Bool
    (and (bvsge x {bv(spec.x64_simm32_min, 64)}) (bvsle x {bv(spec.x64_simm32_max, 64)})))
(define-fun prod_imm_width_ok ((x (_ BitVec 64)) (wb (_ BitVec 64))) Bool
    (ite (= wb {bv(1, 64)}) (and (bvsge x {bv(spec.x64_imm8_min, 64)}) (bvsle x {bv(spec.x64_imm8_max, 64)}))
    (ite (= wb {bv(2, 64)}) (and (bvsge x {bv(spec.x64_imm16_min, 64)}) (bvsle x {bv(spec.x64_imm16_max, 64)}))
    (ite (= wb {bv(4, 64)}) (and (bvsge x {bv(spec.x64_imm32_min, 64)}) (bvsle x {bv(spec.x64_imm32_max, 64)}))
    (ite (= wb {bv(8, 64)}) {w8_branch} {invalid_w_branch})))))
(define-fun isa_imm_width_ok ((x (_ BitVec 64)) (wb (_ BitVec 64))) Bool
    (ite (= wb {bv(1, 64)}) (or (= {sext(extr(7, 0, 'x'), 56)} x) (= {zext(extr(7, 0, 'x'), 56)} x))
    (ite (= wb {bv(2, 64)}) (or (= {sext(extr(15, 0, 'x'), 48)} x) (= {zext(extr(15, 0, 'x'), 48)} x))
    (ite (= wb {bv(4, 64)}) (or (= {sext(extr(31, 0, 'x'), 32)} x) (= {zext(extr(31, 0, 'x'), 32)} x))
    (ite (= wb {bv(8, 64)}) (= {sext(extr(31, 0, 'x'), 32)} x) false)))))
(define-fun prod_shift8_ok ((x (_ BitVec 64))) Bool
    (and (bvsge x {bv(0, 64)}) (bvsle x {bv(spec.x64_shift8_max, 64)})))
(assert (not (and
    (= (prod_simm32_ok iv) (= {sext(extr(31, 0, 'iv'), 32)} iv))
    (= (prod_imm_width_ok iv w) (isa_imm_width_ok iv w))
    (= (prod_shift8_ok sh) (= {zext(extr(7, 0, 'sh'), 56)} sh))
    (not (prod_imm_width_ok iv {bv(0, 64)}))
    (not (prod_imm_width_ok iv {bv(3, 64)}))
    (not (prod_imm_width_ok iv {bv(16, 64)}))
    (not (prod_imm_width_ok iv {bv(17, 64)}))
    (not (prod_imm_width_ok iv {bv(-1, 64)}))
    (not (prod_imm_width_ok {bv(0x80000000, 64)} {bv(8, 64)}))
    (not (prod_imm_width_ok {bv(0x100000000, 64)} {bv(4, 64)}))
    (not (prod_imm_width_ok {bv(65536, 64)} {bv(2, 64)}))
    (not (prod_imm_width_ok {bv(256, 64)} {bv(1, 64)}))
    (not (prod_shift8_ok {bv(256, 64)}))
    (not (prod_shift8_ok {bv(-1, 64)}))
)))
(check-sat)
""",
    ))

    # 16. x86_64 3-byte VEX (`0xC4`) AVX2 bitfield non-overlap & inverted-field decode-encode round-trip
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
(declare-const b0 (_ BitVec 8))
(declare-const b1 (_ BitVec 8))
(declare-const b2 (_ BitVec 8))
(assert (= b0 {bv(spec.x64_vex3_lead, 8)}))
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
    (= b0 {bv(0xC4, 8)})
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

    # 17. Dedicated obligation for `mod_asm/emit_x64.taut::x64_is_lockable_inst` (unrestricted dst kind + op!)
    # Dst kind: 0=Reg, 1=Imm, 2=Mem, 3..7=other. Op id: index in X64_LOCK_UNIVERSE (or >= len -> unknown).
    prod_op_ids = [idx for idx, nm in enumerate(X64_LOCK_UNIVERSE) if nm in spec.x64_lockable_ops]
    spec_op_ids = [idx for idx, nm in enumerate(X64_LOCK_UNIVERSE) if nm in INTEL_SDM_LOCKABLE_SET]
    extra_prod_ops = spec.x64_lockable_ops - set(X64_LOCK_UNIVERSE)
    prod_op_disj = "(or " + " ".join(f"(= op {bv(i, 5)})" for i in prod_op_ids) + ")" if prod_op_ids else "false"
    if extra_prod_ops:
        # Unknown extra mnemonic added to production match arm -> encode as op=31 accepted!
        prod_op_disj = f"(or {prod_op_disj} (= op {bv(31, 5)}))"
    spec_op_disj = "(or " + " ".join(f"(= op {bv(i, 5)})" for i in spec_op_ids) + ")"
    prod_mem_guard = f"(= dst_kind {bv(2, 3)})" if spec.x64_lock_requires_mem else "true"
    obs.append((
        "x64_lock_legality_unrestricted_iff",
        f"""(set-logic QF_BV)
(declare-const nops (_ BitVec 3))
(declare-const dst_kind (_ BitVec 3))
(declare-const op (_ BitVec 5))
(define-fun prod_lock_ok () Bool
    (and (bvuge nops {bv(1, 3)}) {prod_mem_guard} {prod_op_disj}))
(define-fun intel_sdm_lock_ok () Bool
    (and (bvuge nops {bv(1, 3)}) (= dst_kind {bv(2, 3)}) {spec_op_disj}))
(assert (not (and
    ; Full bi-directional iff over ALL (nops, dst_kind, op): rejects standalone lock, reg-reg, `mov`, etc.!
    (= prod_lock_ok intel_sdm_lock_ok)
)))
(check-sat)
""",
    ))

    return obs


# =========================================================================
# 3. RISC-V 64 (`mod_asm/emit_rv64.taut`, `target/riscv32/riscv32.taut`)
# =========================================================================

def build_rv64_obligations(spec: ProdSpec) -> List[Tuple[str, str]]:
    obs: List[Tuple[str, str]] = []
    f_opc = zext("opcode", 25)
    f_rd = shl32(zext("rd", 27), 7)
    f_f3 = shl32(zext("funct3", 29), 12)
    f_rs1 = shl32(zext("rs1", 27), 15)
    f_rs2 = shl32(zext("rs2", 27), 20)
    f_rl = shl32(zext("rl", 31), 25)
    f_aq = shl32(zext("aq", 31), 26)
    f_f5 = shl32(zext("funct5", 27), 27)

    # 18. Dedicated obligation for `mod_asm/emit_rv64.taut::rv64_require_reg` (unrestricted kind/valid/bank/reg!)
    # Kind: 0=Reg, 1..7=other. Bank: 0=GPR, 1=FP, 2..7=other.
    req_kind = f"(= kind {bv(0, 3)})" if spec.rv64_req_checks_kind else "true"
    req_valid = "valid" if spec.rv64_req_checks_valid else "true"
    req_bank = f"(= bank {bv(0, 3)})" if spec.rv64_req_checks_gpr_bank else "true"
    obs.append((
        "rv64_require_reg_unrestricted_iff",
        f"""(set-logic QF_BV)
(declare-const kind (_ BitVec 3))
(declare-const valid Bool)
(declare-const bank (_ BitVec 3))
(declare-const reg (_ BitVec 64))
(define-fun prod_req_gpr () Bool
    (and {req_kind} {req_valid} {req_bank}
         (bvsge reg {bv(spec.rv64_req_reg_min, 64)}) (bvsle reg {bv(spec.rv64_req_reg_max, 64)})))
(define-fun isa_gpr_ok () Bool
    (and (= kind {bv(0, 3)}) valid (= bank {bv(0, 3)}) (= {zext(extr(4, 0, 'reg'), 59)} reg)))
(assert (not (and
    (= prod_req_gpr isa_gpr_ok)
    (=> prod_req_gpr (and (distinct bank {bv(1, 3)}) (= {zext(extr(4, 0, 'reg'), 59)} reg)))
)))
(check-sat)
""",
    ))

    # 19. RV64 R-type + RV64A (`lr.d`/`sc.d`/`amo*.d`) bitfield non-overlap & round-trip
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

    # 20. RV64 I-type (`imm12`), 64b/32b shifts (`shamt6`/`shamt5`), AND Zicsr (`uimm5` + `csr`)
    f_i12 = shl32(zext("imm12", 20), 20)
    w_i = bvor_all([f_opc, f_rd, f_f3, f_rs1, f_i12])
    disj_i = pairwise_disjoint([f_opc, f_rd, f_f3, f_rs1, f_i12])
    f_sh6 = shl32(zext("sh6", 26), 20)
    f_sh6_f6 = shl32(zext("sh_arith", 31), 30)
    w_sh64 = bvor_all([bv(0x13, 32), f_rd, f_f3, f_rs1, f_sh6, f_sh6_f6])
    f_sh5 = shl32(zext("sh5", 27), 20)
    w_sh32 = bvor_all([bv(0x1B, 32), f_rd, f_f3, f_rs1, f_sh5, f_sh6_f6])
    f_csr12 = shl32(zext("csr12", 20), 20)
    f_uimm5 = shl32(zext("uimm5_bv", 27), 15)
    w_csr = bvor_all([bv(0x73, 32), f_rd, f_f3, f_uimm5, f_csr12])
    obs.append((
        "rv64_itype_shift_csr_unrestricted_iff",
        f"""(set-logic QF_BV)
(declare-const opcode (_ BitVec 7))
(declare-const rd (_ BitVec 5))
(declare-const funct3 (_ BitVec 3))
(declare-const rs1 (_ BitVec 5))
(declare-const sh_arith (_ BitVec 1))
(declare-const csr12 (_ BitVec 12))
(declare-const iv (_ BitVec 64))
(declare-const sh64_in (_ BitVec 64))
(declare-const sh32_in (_ BitVec 64))
(declare-const u5_in (_ BitVec 64))
(define-fun prod_imm12_ok ((x (_ BitVec 64))) Bool
    (and (bvsge x {bv(spec.rv64_imm12_min, 64)}) (bvsle x {bv(spec.rv64_imm12_max, 64)})))
(define-fun prod_sh64_ok ((x (_ BitVec 64))) Bool
    (and (bvsge x {bv(0, 64)}) (bvsle x {bv(spec.rv64_shamt64_max, 64)})))
(define-fun prod_sh32_ok ((x (_ BitVec 64))) Bool
    (and (bvsge x {bv(0, 64)}) (bvsle x {bv(spec.rv64_shamt32_max, 64)})))
(define-fun prod_uimm5_ok ((x (_ BitVec 64))) Bool
    (and (bvsge x {bv(0, 64)}) (bvsle x {bv(spec.rv64_uimm5_max, 64)})))
(declare-const imm12 (_ BitVec 12))
(declare-const sh6 (_ BitVec 6))
(declare-const sh5 (_ BitVec 5))
(declare-const uimm5_bv (_ BitVec 5))
(assert (= imm12 {extr(11, 0, 'iv')}))
(assert (= sh6 {extr(5, 0, 'sh64_in')}))
(assert (= sh5 {extr(4, 0, 'sh32_in')}))
(assert (= uimm5_bv {extr(4, 0, 'u5_in')}))
(declare-const wi (_ BitVec 32))
(declare-const wsh64 (_ BitVec 32))
(declare-const wsh32 (_ BitVec 32))
(declare-const wcsr (_ BitVec 32))
(assert (= wi {w_i}))
(assert (= wsh64 {w_sh64}))
(assert (= wsh32 {w_sh32}))
(assert (= wcsr {w_csr}))
(assert (not (and
    (= (prod_imm12_ok iv) (= {sext(extr(31, 20, 'wi'), 52)} iv))
    (= (prod_sh64_ok sh64_in) (= {zext(extr(25, 20, 'wsh64'), 58)} sh64_in))
    (= (prod_sh32_ok sh32_in) (= {zext(extr(24, 20, 'wsh32'), 59)} sh32_in))
    (= (prod_uimm5_ok u5_in) (= {zext(extr(19, 15, 'wcsr'), 59)} u5_in))
    {disj_i}
    {pairwise_disjoint([bv(0x13, 32), f_rd, f_f3, f_rs1, f_sh6, f_sh6_f6])}
    {pairwise_disjoint([bv(0x1B, 32), f_rd, f_f3, f_rs1, f_sh5, f_sh6_f6])}
    {pairwise_disjoint([bv(0x73, 32), f_rd, f_f3, f_uimm5, f_csr12])}
    (= {extr(6, 0, 'wsh64')} {bv(0x13, 7)})
    (= {extr(30, 30, 'wsh64')} sh_arith)
    (= {extr(6, 0, 'wsh32')} {bv(0x1B, 7)})
    (= {extr(30, 30, 'wsh32')} sh_arith)
    (= {extr(6, 0, 'wcsr')} {bv(0x73, 7)})
    (= {extr(31, 20, 'wcsr')} csr12)
    (= {extr(11, 7, 'wcsr')} rd)
)))
(check-sat)
""",
    ))

    # 21. RV64 S/B/U/J scrambled immediates: `u` masks + bit-scattering built DIRECTLY from live-parsed `enc_{s,b,j}`!
    s_fields = [f_opc, f_f3, f_rs1, f_rs2] + _emit_u_slice_fields("simm", 12, spec.rv64_s_umask, spec.rv64_s_slices)
    w_s = bvor_all(s_fields)

    f_b_opc = bv(spec.rv64_b_opcode, 32)
    b_fields = [f_b_opc, f_f3, f_rs1, f_rs2] + _emit_u_slice_fields("bimm", 13, spec.rv64_b_umask, spec.rv64_b_slices)
    w_b = bvor_all(b_fields)

    f_u_hi = shl32(zext("uimm20", 12), 12)
    u_fields = [f_opc, f_rd, f_u_hi]
    w_u = bvor_all(u_fields)

    f_j_opc = bv(spec.rv64_j_opcode, 32)
    j_fields = [f_j_opc, f_rd] + _emit_u_slice_fields("jimm", 21, spec.rv64_j_umask, spec.rv64_j_slices)
    w_j = bvor_all(j_fields)

    obs.append((
        "rv64_s_b_u_j_scrambled_imm_unrestricted_iff",
        f"""(set-logic QF_BV)
(declare-const opcode (_ BitVec 7))
(declare-const rd (_ BitVec 5))
(declare-const funct3 (_ BitVec 3))
(declare-const rs1 (_ BitVec 5))
(declare-const rs2 (_ BitVec 5))
(declare-const simm (_ BitVec 12))
(declare-const bimm_in (_ BitVec 64))
(declare-const uimm20_in (_ BitVec 64))
(declare-const jimm_in (_ BitVec 64))
(define-fun ok_b ((d (_ BitVec 64))) Bool
    (and (bvsge d {bv(-4096, 64)}) (bvsle d {bv(4094, 64)}) (= (bvand d {bv(1, 64)}) {bv(0, 64)})))
(define-fun ok_u ((u (_ BitVec 64))) Bool
    (and (bvsge u {bv(0, 64)}) (bvsle u {bv(spec.rv64_uimm20_max, 64)})))
(define-fun ok_j ((d (_ BitVec 64))) Bool
    (and (bvsge d {bv(-1048576, 64)}) (bvsle d {bv(1048574, 64)}) (= (bvand d {bv(1, 64)}) {bv(0, 64)})))
(declare-const bimm (_ BitVec 13))
(declare-const uimm20 (_ BitVec 20))
(declare-const jimm (_ BitVec 21))
(assert (= bimm {extr(12, 0, 'bimm_in')}))
(assert (= uimm20 {extr(19, 0, 'uimm20_in')}))
(assert (= jimm {extr(20, 0, 'jimm_in')}))
(declare-const ws (_ BitVec 32))
(declare-const wb (_ BitVec 32))
(declare-const wu (_ BitVec 32))
(declare-const wj (_ BitVec 32))
(assert (= ws {w_s}))
(assert (= wb {w_b}))
(assert (= wu {w_u}))
(assert (= wj {w_j}))
; Independent RISC-V ISA architectural decoders:
(define-fun dec_simm () (_ BitVec 12) (concat {extr(31, 25, 'ws')} {extr(11, 7, 'ws')}))
(define-fun dec_bimm () (_ BitVec 13) (concat {extr(31, 31, 'wb')} {extr(7, 7, 'wb')} {extr(30, 25, 'wb')} {extr(11, 8, 'wb')} {bv(0, 1)}))
(define-fun dec_uimm20 () (_ BitVec 20) {extr(31, 12, 'wu')})
(define-fun dec_jimm () (_ BitVec 21) (concat {extr(31, 31, 'wj')} {extr(19, 12, 'wj')} {extr(20, 20, 'wj')} {extr(30, 21, 'wj')} {bv(0, 1)}))
(assert (not (and
    {pairwise_disjoint(s_fields)}
    {pairwise_disjoint(b_fields)}
    {pairwise_disjoint(u_fields)}
    {pairwise_disjoint(j_fields)}
    (= {extr(6, 0, 'wb')} {bv(0x63, 7)})
    (= {extr(6, 0, 'wj')} {bv(0x6F, 7)})
    (= dec_simm simm)
    (= (ok_b bimm_in) (= {sext('dec_bimm', 51)} bimm_in))
    (= (ok_u uimm20_in) (= {zext('dec_uimm20', 44)} uimm20_in))
    (= (ok_j jimm_in) (= {sext('dec_jimm', 43)} jimm_in))
)))
(check-sat)
""",
    ))

    # 22. Non-Vacuous Two-Pass Assembler Size Invariant derived from BOTH production branches!
    mat_lit = "true" if spec.two_pass_match_ok else "false"
    mis_lit = "true" if spec.two_pass_mismatch_ok else "false"
    obs.append((
        "two_pass_size_invariant_unrestricted_iff",
        f"""(set-logic QF_BV)
(declare-const off0 (_ BitVec 64))
(declare-const p1_a (_ BitVec 64))
(declare-const p2_a (_ BitVec 64))
(declare-const p1_b (_ BitVec 64))
(declare-const p2_b (_ BitVec 64))
(define-fun step_ok ((p1 (_ BitVec 64)) (p2 (_ BitVec 64))) Bool (ite (= p1 p2) {mat_lit} {mis_lit}))
(define-fun step_next ((off (_ BitVec 64)) (p2 (_ BitVec 64))) (_ BitVec 64) (bvadd off p2))
(define-fun seq_ok () Bool (and (step_ok p1_a p2_a) (step_ok p1_b p2_b)))
(define-fun p1_end () (_ BitVec 64) (bvadd (bvadd off0 p1_a) p1_b))
(define-fun p2_end () (_ BitVec 64) (step_next (step_next off0 p2_a) p2_b))
(assert (not (and
    (=> (step_ok p1_a p2_a) (= (step_next off0 p2_a) (bvadd off0 p1_a)))
    (=> seq_ok (= p2_end p1_end))
    (=> (= p1_a p2_a) (step_ok p1_a p2_a))
    (=> (and (= p1_a p2_a) (= p1_b p2_b)) seq_ok)
    (=> (distinct p1_a p2_a) (not (step_ok p1_a p2_a)))
    (=> (or (distinct p1_a p2_a) (distinct p1_b p2_b)) (not seq_ok))
)))
(check-sat)
""",
    ))

    return obs


# =========================================================================
# 4. End-to-End Live Source-Text Mutation Controls (`expect_sat=True`)
# =========================================================================

def _find_ob(obs: List[Tuple[str, str]], target: str) -> str:
    for nm, smt in obs:
        if nm == target:
            return smt
    raise RuntimeError(f"missing obligation `{target}` for mutation control")


def _mutate_src(sources: Dict[str, str], rel_path: str, old: str, new: str) -> Dict[str, str]:
    mut = dict(sources)
    if old not in mut[rel_path]:
        raise RuntimeError(f"[MUT_SETUP FAIL] `{old}` not found in `{rel_path}`")
    mut[rel_path] = mut[rel_path].replace(old, new, 1)
    return mut


def build_source_mutation_controls(sources: Dict[str, str]) -> List[Tuple[str, str]]:
    """Mutate REAL `.taut` source text, re-run `extract_production_spec_from_sources`, and run real Z3 builders!"""
    controls: List[Tuple[str, str, str, str, str]] = [
        # (mut_name, rel_path, old_src_snippet, new_src_snippet, target_obligation_name)
        ("mut_src_a64_orn_opcode_to_orr", "mod_asm/emit_a64.taut", "0x2a200000", "0x2a000000", "a64_orn_mvn_shifted_roundtrip"),
        ("mut_src_a64_addsub_imm12_4097", "mod_asm/emit_a64.taut", "iv >= 0 && iv <= 4095", "iv >= 0 && iv <= 4097", "a64_addsub_imm_unrestricted_iff"),
        ("mut_src_a64_shift64_relax_64", "mod_asm/emit_a64.taut", "    if is64 { sh >= 0 && sh <= 63 }", "    if is64 { sh >= 0 && sh <= 64 }", "a64_shift_bounds_unrestricted_iff"),
        ("mut_src_a64_addsub_banks_always_false", "asm_parse/regs.taut", "if is_flag { a64_bank_is_gpr_or_zr(dst_bank) } else { a64_bank_is_gpr_or_sp(dst_bank) }", "if is_flag { false } else { false }", "a64_reg_bank_separation"),
        ("mut_src_a64_mov_banks_trailing_false", "asm_parse/regs.taut", "    true\n}\n\n// ARMv8 UAL `add`/`sub`", "    false\n}\n\n// ARMv8 UAL `add`/`sub`", "a64_reg_bank_separation"),
        ("mut_src_a64_bank_helper_gpr_or_sp", "asm_parse/regs.taut", "bank == REG_BANK_GPR || bank == REG_BANK_SP", "bank == REG_BANK_GPR || bank == REG_BANK_ZR", "a64_reg_bank_separation"),
        ("mut_src_a64_svc_uimm16_65536", "mod_asm/emit_a64.taut", "    v >= 0 && v <= 65535", "    v >= 0 && v <= 65536", "a64_svc_uimm16_unrestricted_iff"),
        ("mut_src_x64_sib_allow_rsp", "mod_asm/emit_x64.taut", "idx_reg == 4", "idx_reg == 99", "x64_rex_modrm_sib_unrestricted_iff"),
        ("mut_src_x64_imm_width_w4_relax", "mod_asm/emit_x64.taut", "v <= 4294967295", "v <= 4294967296", "x64_imm_width_and_shift8_unrestricted_iff"),
        ("mut_src_x64_imm_width_else_accept", "mod_asm/emit_x64.taut", "    else { false }\n}", "    else { true }\n}", "x64_imm_width_and_shift8_unrestricted_iff"),
        ("mut_src_x64_lock_allow_mov", "mod_asm/emit_x64.taut", '"xadd" |', '"mov" | "xadd" |', "x64_lock_legality_unrestricted_iff"),
        ("mut_src_rv64_req_allow_fp_bank", "mod_asm/emit_rv64.taut", "|| op.reg_bank != REG_BANK_GPR", "", "rv64_require_reg_unrestricted_iff"),
        ("mut_src_rv64_enc_b_umask_8189", "target/riscv32/riscv32.taut", "imm_bytes & 8191", "imm_bytes & 8189", "rv64_s_b_u_j_scrambled_imm_unrestricted_iff"),
        ("mut_src_rv64_enc_b_imm_scatter", "target/riscv32/riscv32.taut", "11..8: (u >> 1) & 15", "11..8: (u >> 2) & 15", "rv64_s_b_u_j_scrambled_imm_unrestricted_iff"),
        ("mut_src_rv64_enc_j_imm_scatter", "target/riscv32/riscv32.taut", "20: (u >> 11) & 1", "20: (u >> 12) & 1", "rv64_s_b_u_j_scrambled_imm_unrestricted_iff"),
        ("mut_src_two_pass_always_reject", "mod_asm/obj_bridge.taut", "    Ok(true)\n}\n\n// Fail-closed check enforcing that every non-BSS label", '    Err("always")\n}\n\n// Fail-closed check enforcing that every non-BSS label', "two_pass_size_invariant_unrestricted_iff"),
        ("mut_src_two_pass_drop_eq_check", "mod_asm/obj_bridge.taut", "if pred_len != actual_len {", "if false {", "two_pass_size_invariant_unrestricted_iff"),
    ]
    out: List[Tuple[str, str]] = []
    for mut_name, rel_path, old_s, new_s, ob_name in controls:
        mut_sources = _mutate_src(sources, rel_path, old_s, new_s)
        mut_spec = extract_production_spec_from_sources(mut_sources)
        if mut_name == "mut_src_two_pass_drop_eq_check":
            # Verify dropped-comparison fallback faithfully extracts `(mismatch_ok=True, match_ok=True)`!
            assert mut_spec.two_pass_mismatch_ok and mut_spec.two_pass_match_ok
        all_obs = (
            build_a64_obligations(mut_spec)
            + build_x64_obligations(mut_spec)
            + build_rv64_obligations(mut_spec)
        )
        out.append((mut_name, _find_ob(all_obs, ob_name)))
    return out


def verify_extractor_fail_closed_mutations(sources: Dict[str, str]) -> int:
    """Verify unexpected extra branches, trailing ops, non-returning `Err(...)`, or conjunctions fail closed during live extraction!"""
    cases: List[Tuple[str, str, str, str]] = [
        (
            "mut_src_two_pass_extra_err_branch",
            "mod_asm/obj_bridge.taut",
            "    if pred_len != actual_len {",
            '    return Err("extra_unmodeled_branch")\n    if pred_len != actual_len {',
        ),
        (
            "mut_src_two_pass_nonreturning_err",
            "mod_asm/obj_bridge.taut",
            "        return Err(\n            f\"{arch_tag} line",
            "        Err(\n            f\"{arch_tag} line",
        ),
        (
            "mut_src_two_pass_double_err_stmt",
            "mod_asm/obj_bridge.taut",
            "    Ok(true)\n}\n\n// Fail-closed check enforcing that every non-BSS label",
            '    Err("first")\n    Err("second")\n}\n\n// Fail-closed check enforcing that every non-BSS label',
        ),
        (
            "mut_src_rv64_enc_b_trailing_mask",
            "target/riscv32/riscv32.taut",
            "imm_bytes & 8191",
            "imm_bytes & 8191 & 8189",
        ),
        (
            "mut_src_rv64_enc_b_shadow_u",
            "target/riscv32/riscv32.taut",
            "    let u = imm_bytes & 8191",
            "    if false { let u = imm_bytes & 8191 }\n    var u = 0",
        ),
        (
            "mut_src_rv64_enc_b_str_paren",
            "target/riscv32/riscv32.taut",
            "6..0: 0x63,",
            '6..0: helper("("),',
        ),
        (
            "mut_src_a64_bank_helper_conjunction",
            "asm_parse/regs.taut",
            "bank == REG_BANK_GPR || bank == REG_BANK_SP",
            "bank == REG_BANK_GPR && bank == REG_BANK_SP",
        ),
        (
            "mut_src_a64_mov_banks_extra_if",
            "asm_parse/regs.taut",
            "    true\n}\n\n// ARMv8 UAL `add`/`sub`",
            "    if dst_bank == REG_BANK_GPR { return false }\n    true\n}\n\n// ARMv8 UAL `add`/`sub`",
        ),
        (
            "mut_src_x64_imm_width_extra_w16_branch",
            "mod_asm/emit_x64.taut",
            "    else { false }\n}",
            "    else if w == 16 { true }\n    else { false }\n}",
        ),
    ]
    for name, rel_path, old_s, new_s in cases:
        mut_src = _mutate_src(sources, rel_path, old_s, new_s)
        caught = False
        try:
            extract_production_spec_from_sources(mut_src)
        except RuntimeError as e:
            if "PROD_EXTRACT FAIL" in str(e):
                caught = True
        if not caught:
            raise RuntimeError(f"[MOD_ASM_Z3 FAIL] extractor failed to reject `{name}` fail-closed")
        print(f"  [EXTRACT-FAIL-CLOSED] {name} (rejected fail-closed by extractor)")
    return len(cases)


def main() -> int:
    z3 = find_z3()
    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    sources = load_production_sources(repo_root)
    spec = extract_production_spec_from_sources(sources)
    print(
        f"  [PROD-EXTRACT] Live-parsed `.taut` encoders: "
        f"a64_orn=0x{spec.a64_orn_base:08x}, a64_ext=0x{spec.a64_addsub_ext_base:08x}, "
        f"x64_rex_hi4=0x{spec.x64_rex_hi4:x}, x64_lock_ops={len(spec.x64_lockable_ops)}, "
        f"rv_b_slices={len(spec.rv64_b_slices)}, rv_j_slices={len(spec.rv64_j_slices)}, "
        f"two_pass=({spec.two_pass_mismatch_ok},{spec.two_pass_match_ok})"
    )

    pos_obs = (
        build_a64_obligations(spec)
        + build_x64_obligations(spec)
        + build_rv64_obligations(spec)
    )
    neg_obs = build_source_mutation_controls(sources)

    for name, smt in pos_obs:
        run_z3(z3, smt, name, expect_sat=False)
        print(f"  [UNSAT] {name}")

    for name, smt in neg_obs:
        run_z3(z3, smt, name, expect_sat=True)
        print(f"  [SAT-SRC-MUT] {name} (source mutation caught via live extraction + Z3)")

    ext_muts = verify_extractor_fail_closed_mutations(sources)

    print(
        f"MOD_ASM Z3 QF_BV VERIFIER PASS: {len(pos_obs)}/{len(pos_obs)} live-source-tethered "
        f"obligations UNSAT + {len(neg_obs) + ext_muts}/{len(neg_obs) + ext_muts} end-to-end source-text mutation controls caught!"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
