#!/usr/bin/env python3
"""scripts/verify_leaf_cert_z3free.py — Strictly Z3-Free 5-ISA × 3-Object-Format E2E Replay Suite

Verifies `kova-mc-cert-v2` offline independent certificate replay in an ACTUAL Z3-free
environment where `z3` is completely scrubbed from `PATH` (`shutil.which("z3") is None`):
  - Positive matrix across ALL 9 target/object-format combinations spanning 5 ISAs × 3 Object Formats:
    1. `aarch64-macos`   (AArch64 / Mach-O 64)
    2. `aarch64-linux`   (AArch64 / ELF64)
    3. `aarch64-windows` (AArch64 / PE-COFF `0xAA64`)
    4. `x86_64-linux`    (x86_64  / ELF64 SysV)
    5. `x86_64-macos`    (x86_64  / Mach-O 64 SysV)
    6. `x86_64-windows`  (x86_64  / PE-COFF `0x8664` Win64 ABI)
    7. `riscv64-linux`   (RISC-V 64 / ELF64 LP64D)
    8. `riscv32`         (RISC-V 32 / ELF32 ILP32)
    9. `thumbv7em`       (ARMv7-M Cortex-M4 / ELF32 Thumb-2 AAPCS32)
  - All 8 adversarial negative controls (EVERY ONE MUST FAIL CLOSED with ZERO Z3!):
    - Neg-1: Legacy `kova-mc-receipt-v1` REJECTED by `--replay-cert` across all 5 ISAs
    - Neg-2: Invalid SAT witness (`kir_assume` violation & `kir_trap` trigger, re-sealed) -> REJECTED across all 5 ISAs
    - Neg-3: Cross-query replay (`max_u8` v2 cert -> `clamp_i32`, raw + spliced/re-sealed) -> REJECTED across all 5 ISAs
    - Neg-4: 1-bit flip in `.o`/`.obj` branch condition across ALL 5 ISAs (including `x86_64-windows`, `aarch64-windows`,
             `riscv32`, `thumbv7em`), both raw AND freshly re-sealed -> REJECTED!
    - Neg-5: Corrupted single LRAT proof step (raw & freshly re-sealed) -> REJECTED across all 5 ISAs
    - Neg-6: Target-ISA mismatch (raw & header-forged/re-sealed across AArch64/x86_64/RV64/RV32/Thumbv7em) -> REJECTED!
    - Neg-7: SysV `x86_64` cert REJECTED on Win64 `x86_64-windows` `.obj` (ABI mismatch, raw + header-forged/re-sealed!)
    - Neg-8: Bad Thumb LSB=0 (`st_value &= ~1`) on `thumbv7em` ELF32 `STT_FUNC` (raw + re-sealed!) -> REJECTED!
    - Neg-9: Bounded-memory narrow sign-vs-zero load flip (`ldrsb`->`ldrb`, `movsx`->`movzx`, `lbu`->`lb`, `sxtb.w`->`uxtb.w`)
             in `.o`/`.obj` (raw + freshly re-sealed) across ALL 5 ISAs -> REJECTED!
    - Neg-10: Bounded-memory store-offset mutation (`p+1` -> `p+2` in `store_load_overlap_u32`, raw + freshly re-sealed)
              across ALL 5 ISAs -> REJECTED!
    - Neg-11: Post-state-only memory tamper in `swap_pair_i32` (return value stays bit-identical, only final memory differs,
              raw + freshly re-sealed) across ALL 5 ISAs -> REJECTED!
"""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time


LEAF_KIR_64 = """module "leaf_z3free_multi_isa_e2e"

fn @max_u8(i64, i64) -> (i64) cc(c) {
entry(i64 %x, i64 %y):
    %c = icmp.ult.i1 %x, %y
    %r = select.i64 %c, %y, %x
    ret %r
}

fn @clamp_i32(i32, i32, i32) -> (i32) cc(c) {
entry(i32 %x, i32 %lo, i32 %hi):
    %lt = icmp.slt.i1 %x, %lo
    br %lt, ret_lo(), chk_hi()
ret_lo():
    ret %lo
chk_hi():
    %gt = icmp.sgt.i1 %x, %hi
    br %gt, ret_hi(), ret_x()
ret_hi():
    ret %hi
ret_x():
    ret %x
}

fn @clamp_i32_diamond(i32, i32, i32) -> (i32) cc(c) {
entry(i32 %x, i32 %lo, i32 %hi):
    %lt = icmp.slt.i1 %x, %lo
    br %lt, lo_blk(), chk_hi()
lo_blk():
    jmp merge(%lo)
chk_hi():
    %gt = icmp.sgt.i1 %x, %hi
    br %gt, hi_blk(), keep_blk()
hi_blk():
    jmp merge(%hi)
keep_blk():
    jmp merge(%x)
merge(i32 %res):
    ret %res
}

fn @abs_i64(i64) -> (i64) cc(c) {
entry(i64 %x):
    %z = const.i64 0
    %neg_c = icmp.slt.i1 %x, %z
    br %neg_c, is_neg(), is_pos()
is_neg():
    %nx = sub.wrap.i64 %z, %x
    jmp done(%nx)
is_pos():
    jmp done(%x)
done(i64 %res):
    ret %res
}

fn @sat_add_u32(i32, i32) -> (i32) cc(c) {
entry(i32 %a, i32 %b):
    %sum = add.wrap.i32 %a, %b
    %ovf = icmp.ult.i1 %sum, %a
    br %ovf, clamp_max(), ok_sum()
clamp_max():
    %maxu = const.i32 4294967295
    jmp done(%maxu)
ok_sum():
    jmp done(%sum)
done(i32 %res):
    ret %res
}

fn @bit_select_u64(i64, i64, i64) -> (i64) cc(c) {
entry(i64 %mask, i64 %a, i64 %b):
    %d = xor.i64 %a, %b
    %m = and.i64 %d, %mask
    %r = xor.i64 %b, %m
    ret %r
}

fn @max_u8_guarded(i64, i64) -> (i64) cc(c) {
entry(i64 %x, i64 %y):
    %c255 = const.i64 255
    %bx = icmp.ule.i1 %x, %c255
    %by = icmp.ule.i1 %y, %c255
    %ok = and.i1 %bx, %by
    assume %ok
    %c = icmp.ult.i1 %x, %y
    %r = select.i64 %c, %y, %x
    ret %r
}

fn @assert_trap_leaf(i64) -> (i64) cc(c) {
entry(i64 %x):
    %z = const.i64 0
    %ok = icmp.ne.i1 %x, %z
    assert %ok
    %one = const.i64 1
    %r = add.wrap.i64 %x, %one
    ret %r
}

fn @switch_u8_leaf(i8) -> (i64) cc(c) {
entry(i8 %tag):
    switch %tag, def_blk(), [1 => b0(), 7 => b1(), 42 => b2()]
b0():
    %c10 = const.i64 10
    ret %c10
b1():
    %c20 = const.i64 20
    ret %c20
b2():
    %c30 = const.i64 30
    ret %c30
def_blk():
    %c99 = const.i64 99
    ret %c99
}

fn @add_ovf_guarded(i64, i64) -> (i64) cc(c) {
entry(i64 %x, i64 %y):
    %r = add.ovf.i64 %x, %y
    ret %r
}
"""

LEAF_KIR_32 = """module "leaf_z3free_mcu32_e2e"

fn @max_u8(i32, i32) -> (i32) cc(c) {
entry(i32 %x, i32 %y):
    %c = icmp.ult.i1 %x, %y
    %r = select.i32 %c, %y, %x
    ret %r
}

fn @max_i8(i8, i8) -> (i8) cc(c) {
entry(i8 %x, i8 %y):
    %c = icmp.slt.i1 %x, %y
    %r = select.i8 %c, %y, %x
    ret %r
}

fn @clamp_i32(i32, i32, i32) -> (i32) cc(c) {
entry(i32 %x, i32 %lo, i32 %hi):
    %lt = icmp.slt.i1 %x, %lo
    br %lt, ret_lo(), chk_hi()
ret_lo():
    ret %lo
chk_hi():
    %gt = icmp.sgt.i1 %x, %hi
    br %gt, ret_hi(), ret_x()
ret_hi():
    ret %hi
ret_x():
    ret %x
}

fn @clamp_i32_diamond(i32, i32, i32) -> (i32) cc(c) {
entry(i32 %x, i32 %lo, i32 %hi):
    %lt = icmp.slt.i1 %x, %lo
    br %lt, lo_blk(), chk_hi()
lo_blk():
    jmp merge(%lo)
chk_hi():
    %gt = icmp.sgt.i1 %x, %hi
    br %gt, hi_blk(), keep_blk()
hi_blk():
    jmp merge(%hi)
keep_blk():
    jmp merge(%x)
merge(i32 %res):
    ret %res
}

fn @abs_i32(i32) -> (i32) cc(c) {
entry(i32 %x):
    %z = const.i32 0
    %neg_c = icmp.slt.i1 %x, %z
    br %neg_c, is_neg(), is_pos()
is_neg():
    %nx = sub.wrap.i32 %z, %x
    jmp done(%nx)
is_pos():
    jmp done(%x)
done(i32 %res):
    ret %res
}

fn @sat_add_u32(i32, i32) -> (i32) cc(c) {
entry(i32 %a, i32 %b):
    %sum = add.wrap.i32 %a, %b
    %ovf = icmp.ult.i1 %sum, %a
    br %ovf, clamp_max(), ok_sum()
clamp_max():
    %maxu = const.i32 4294967295
    jmp done(%maxu)
ok_sum():
    jmp done(%sum)
done(i32 %res):
    ret %res
}

fn @bit_select_u32(i32, i32, i32) -> (i32) cc(c) {
entry(i32 %mask, i32 %a, i32 %b):
    %d = xor.i32 %a, %b
    %m = and.i32 %d, %mask
    %r = xor.i32 %b, %m
    ret %r
}

fn @max_u8_guarded(i32, i32) -> (i32) cc(c) {
entry(i32 %x, i32 %y):
    %c255 = const.i32 255
    %bx = icmp.ule.i1 %x, %c255
    %by = icmp.ule.i1 %y, %c255
    %ok = and.i1 %bx, %by
    assume %ok
    %c = icmp.ult.i1 %x, %y
    %r = select.i32 %c, %y, %x
    ret %r
}

fn @assert_trap_leaf(i32) -> (i32) cc(c) {
entry(i32 %x):
    %z = const.i32 0
    %ok = icmp.ne.i1 %x, %z
    assert %ok
    %one = const.i32 1
    %r = add.wrap.i32 %x, %one
    ret %r
}

fn @switch_u8_leaf(i8) -> (i32) cc(c) {
entry(i8 %tag):
    switch %tag, def_blk(), [1 => b0(), 7 => b1(), 42 => b2()]
b0():
    %c10 = const.i32 10
    ret %c10
b1():
    %c20 = const.i32 20
    ret %c20
b2():
    %c30 = const.i32 30
    ret %c30
def_blk():
    %c99 = const.i32 99
    ret %c99
}

fn @add_ovf_i32(i32, i32) -> (i32) cc(c) {
entry(i32 %x, i32 %y):
    %r = add.ovf.i32 %x, %y
    ret %r
}

fn @sub_ovf_i32(i32, i32) -> (i32) cc(c) {
entry(i32 %x, i32 %y):
    %r = sub.ovf.i32 %x, %y
    ret %r
}

fn @neg_ovf_i32(i32) -> (i32) cc(c) {
entry(i32 %x):
    %r = neg.ovf.i32 %x
    ret %r
}
"""

MEM_LEAF_KIR = """module "leaf_z3free_mem_5isa_e2e"

fn @load_sum_u8_i8(ptr) -> (i32) cc(c) {
entry(ptr %p):
    %b0 = load.i8 %p, align 1
    %u0 = zext.i32 %b0
    %one = const.i32 1
    %p1 = ptr_add.ptr %p, %one
    %b1 = load.i8 %p1, align 1
    %s1 = sext.i32 %b1
    %sum = add.wrap.i32 %u0, %s1
    ret %sum
}

fn @load_mix_u16_i16(ptr) -> (i32) cc(c) {
entry(ptr %p):
    %h0 = load.i16 %p, align 2
    %u0 = zext.i32 %h0
    %two = const.i32 2
    %p2 = ptr_add.ptr %p, %two
    %h1 = load.i16 %p2, align 2
    %s1 = sext.i32 %h1
    %diff = sub.wrap.i32 %u0, %s1
    ret %diff
}

fn @store_load_overlap_u32(ptr, i32) -> (i32) cc(c) {
entry(ptr %p, i32 %v):
    store %p, %v, align 4
    %one = const.i32 1
    %p1 = ptr_add.ptr %p, %one
    %b = const.i8 90
    store %p1, %b, align 1
    %out = load.i32 %p, align 4
    ret %out
}

fn @swap_pair_i32(ptr) -> (i32) cc(c) {
entry(ptr %p):
    %a = load.i32 %p, align 4
    %four = const.i32 4
    %p4 = ptr_add.ptr %p, %four
    %b = load.i32 %p4, align 4
    store %p, %b, align 4
    store %p4, %a, align 4
    ret %a
}

fn @clamp_mem_i32(ptr, i32, i32) -> (i32) cc(c) {
entry(ptr %p, i32 %lo, i32 %hi):
    %x = load.i32 %p, align 4
    %lt = icmp.slt.i1 %x, %lo
    br %lt, use_lo(), chk_hi()
use_lo():
    jmp merge(%lo)
chk_hi():
    %gt = icmp.sgt.i1 %x, %hi
    br %gt, use_hi(), keep_x()
use_hi():
    jmp merge(%hi)
keep_x():
    jmp merge(%x)
merge(i32 %res):
    store %p, %res, align 4
    ret %res
}

fn @stack_scratch_i32(i32, i8) -> (i32) cc(c) {
entry(i32 %x, i8 %b):
    %s = stack_slot.ptr 8, align 4
    store %s, %x, align 4
    %one = const.i32 1
    %s1 = ptr_add.ptr %s, %one
    store %s1, %b, align 1
    %r = load.i32 %s, align 4
    ret %r
}

fn @alias_two_ptrs_i32(ptr, ptr) -> (i32) cc(c) {
entry(ptr %p, ptr %q):
    %c1 = const.i32 17
    %c2 = const.i32 42
    store %p, %c1, align 4
    store %q, %c2, align 4
    %v = load.i32 %p, align 4
    ret %v
}

fn @load_u8_lshr1(ptr) -> (i32) cc(c) {
entry(ptr %p):
    %b = load.i8 %p, align 1
    %one = const.i8 1
    %sh = lshr.i8 %b, %one
    %r = zext.i32 %sh
    ret %r
}

fn @load_u16_lshr1(ptr) -> (i32) cc(c) {
entry(ptr %p):
    %h = load.i16 %p, align 2
    %one = const.i16 1
    %sh = lshr.i16 %h, %one
    %r = zext.i32 %sh
    ret %r
}

fn @load_i8_direct_cmp(ptr) -> (i32) cc(c) {
entry(ptr %p):
    %b0 = load.i8 %p, align 1
    %one = const.i32 1
    %p1 = ptr_add.ptr %p, %one
    %b1 = load.i8 %p1, align 1
    %lt = icmp.slt.i1 %b0, %b1
    br %lt, ret_b0(), ret_b1()
ret_b0():
    %r0 = sext.i32 %b0
    ret %r0
ret_b1():
    %r1 = sext.i32 %b1
    ret %r1
}

fn @load_i16_direct_cmp(ptr) -> (i32) cc(c) {
entry(ptr %p):
    %h0 = load.i16 %p, align 2
    %two = const.i32 2
    %p2 = ptr_add.ptr %p, %two
    %h1 = load.i16 %p2, align 2
    %lt = icmp.slt.i1 %h0, %h1
    br %lt, ret_h0(), ret_h1()
ret_h0():
    %r0 = sext.i32 %h0
    ret %r0
ret_h1():
    %r1 = sext.i32 %h1
    ret %r1
}

fn @load_i8_add_cmp_eq(ptr) -> (i32) cc(c) {
entry(ptr %p):
    %b = load.i8 %p, align 1
    %one = const.i8 1
    %s = add.wrap.i8 %b, %one
    %z = const.i8 0
    %eq = icmp.eq.i1 %s, %z
    %c1 = const.i32 1
    %c0 = const.i32 0
    %r = select.i32 %eq, %c1, %c0
    ret %r
}

fn @load_i8_ashr1(ptr) -> (i32) cc(c) {
entry(ptr %p):
    %b = load.i8 %p, align 1
    %one = const.i8 1
    %sh = ashr.i8 %b, %one
    %r = sext.i32 %sh
    ret %r
}

fn @load_u8_add_lshr1(ptr) -> (i32) cc(c) {
entry(ptr %p):
    %b = load.i8 %p, align 1
    %one = const.i8 1
    %s = add.wrap.i8 %b, %one
    %sh = lshr.i8 %s, %one
    %r = zext.i32 %sh
    ret %r
}
"""

MEM_FNS = (
    "load_sum_u8_i8",
    "load_mix_u16_i16",
    "store_load_overlap_u32",
    "swap_pair_i32",
    "clamp_mem_i32",
    "stack_scratch_i32",
    "alias_two_ptrs_i32",
    "load_u8_lshr1",
    "load_u16_lshr1",
    "load_i8_direct_cmp",
    "load_i16_direct_cmp",
    "load_i8_add_cmp_eq",
    "load_i8_ashr1",
    "load_u8_add_lshr1",
)

COMMON_FNS_64 = (
    "max_u8",
    "clamp_i32",
    "clamp_i32_diamond",
    "abs_i64",
    "sat_add_u32",
    "bit_select_u64",
    "max_u8_guarded",
    "assert_trap_leaf",
    "switch_u8_leaf",
)

COMMON_FNS_32 = (
    "max_u8",
    "max_i8",
    "clamp_i32",
    "clamp_i32_diamond",
    "abs_i32",
    "sat_add_u32",
    "bit_select_u32",
    "max_u8_guarded",
    "assert_trap_leaf",
    "switch_u8_leaf",
)

# All 9 target/object-format combinations across ALL 5 ISAs × 3 Object Formats:
# (target_triple, expected_arch, expected_format, is_32bit, extra_ovf_fns, file_ext)
TARGETS = (
    ("aarch64-macos", "aarch64", "macho", False, ("add_ovf_guarded",), ".o"),
    ("aarch64-linux", "aarch64", "elf64", False, ("add_ovf_guarded",), ".o"),
    ("aarch64-windows", "aarch64", "pecoff", False, ("add_ovf_guarded",), ".obj"),
    ("x86_64-linux", "x86_64", "elf64", False, ("add_ovf_guarded",), ".o"),
    ("x86_64-macos", "x86_64", "macho", False, ("add_ovf_guarded",), ".o"),
    ("x86_64-windows", "x86_64", "pecoff", False, ("add_ovf_guarded",), ".obj"),
    ("riscv64-linux", "riscv64", "elf64", False, (), ".o"),
    ("riscv32", "riscv32", "elf32", True, (), ".o"),
    ("thumbv7em", "thumbv7em", "elf32", True, ("add_ovf_i32", "sub_ovf_i32", "neg_ovf_i32"), ".o"),
)


def build_z3free_env(kova_path: str) -> dict[str, str]:
    """Return an environment with EVERY directory containing a `z3` binary removed from PATH."""
    env = dict(os.environ)
    orig_path = env.get("PATH", "")
    kept: list[str] = []
    for d in orig_path.split(os.pathsep):
        if not d:
            continue
        if os.path.exists(os.path.join(d, "z3")) or os.path.exists(os.path.join(d, "z3.exe")):
            continue
        kept.append(d)
    kova_dir = os.path.dirname(os.path.abspath(kova_path))
    if kova_dir and not os.path.exists(os.path.join(kova_dir, "z3")):
        kept.insert(0, kova_dir)
    env["PATH"] = os.pathsep.join(kept)
    assert shutil.which("z3", path=env["PATH"]) is None, f"z3 STILL reachable on scrubbed PATH: {env['PATH']}"
    return env


def canonical_bv_cert_str(cert: dict) -> str:
    kind = json.dumps(cert["kind"])
    bsteps = ",".join("[" + ",".join(str(x) for x in st) + "]" for st in cert["bounds_steps"])
    lsteps = ",".join(
        "["
        + str(st[0])
        + ","
        + str(st[1])
        + ",["
        + ",".join(str(x) for x in st[2])
        + "],["
        + ",".join(str(x) for x in st[3])
        + "]]"
        for st in cert["lrat_steps"]
    )
    return f'{{"kind": {kind}, "bounds_steps": [{bsteps}], "lrat_steps": [{lsteps}]}}'


def reseal_v2_bundle(bundle: dict) -> dict:
    """Recompute the exact `bundle_sha256` seal of a tampered `kova-mc-cert-v2` dict
    so negative controls prove the cryptographic/mathematical proof checker rejects
    forgeries EVEN WHEN an attacker holds full control of the bundle hash!"""
    b = dict(bundle)
    off_s = "null" if b["code_offset"] is None else str(b["code_offset"])
    tf = lambda v: "true" if v else "false"
    payload = (
        f"schema={b['schema']}\n"
        f"endpoint={b['endpoint']}\n"
        f"verdict={b['verdict']}\n"
        f"independent_replay={tf(b['independent_replay'])}\n"
        f"z3_used={tf(b['z3_used'])}\n"
        f"arch={b['arch']}\n"
        f"format={b['format']}\n"
        f"symbol={b['symbol']}\n"
        f"code_offset={off_s}\n"
        f"code_size={b['code_size']}\n"
        f"object_sha256={b['object_sha256']}\n"
        f"code_sha256={b['code_sha256']}\n"
        f"kir_sha256={b['kir_sha256']}\n"
        f"kir_fn_hash={b['kir_fn_hash']}\n"
        f"isa_model_version={b['isa_model_version']}\n"
        f"solver={b['solver']}\n"
        f"lean4_anchors={'|'.join(b['lean4_anchors'])}\n"
        f"abi_assumptions={'|'.join(b['abi_assumptions'])}\n"
        f"code_hex_items={','.join(b['code_hex_items'])}\n"
        f"param_widths={','.join(str(x) for x in b['param_widths'])}\n"
        f"sat_witness_dec={','.join(b['sat_witness_dec'])}\n"
        f"sat_witness_verified={tf(b['sat_witness_verified'])}\n"
        f"unsat_cert={canonical_bv_cert_str(b['unsat_cert'])}\n"
        f"unsat_cert_verified={tf(b['unsat_cert_verified'])}\n"
        f"detail={b['detail']}\n"
    )
    b["bundle_sha256"] = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    return b


def run_cmd(cmd: list[str], env: dict[str, str], timeout: int = 120) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=timeout)


def flip_branch_bit_in_obj(arch: str, raw_obj: bytearray, code_offset: int, code_size: int) -> None:
    """Flip 1 architectural branch condition bit inside `clamp_i32` for `arch`."""
    if arch == "aarch64":
        for i in range(0, code_size - 3, 4):
            w = int.from_bytes(raw_obj[code_offset + i : code_offset + i + 4], "little")
            if (w & 0xFF000010) == 0x54000000:  # B.cond -> flip cond bit 0 (`b.lt` <-> `b.ge`)
                raw_obj[code_offset + i : code_offset + i + 4] = (w ^ 1).to_bytes(4, "little")
                return
        raise AssertionError("aarch64 B.cond not found in clamp_i32")
    if arch == "x86_64":
        for i in range(code_size - 1):
            b0 = raw_obj[code_offset + i]
            b1 = raw_obj[code_offset + i + 1]
            if b0 == 0x0F and 0x80 <= b1 <= 0x8F:
                raw_obj[code_offset + i + 1] ^= 1  # `jl` (0x8c) <-> `jge` (0x8d)
                return
        raise AssertionError("x86_64 `jcc rel32` (0f 8x) not found in clamp_i32")
    if arch in ("riscv64", "riscv32"):
        i = 0
        while i + 4 <= code_size:
            h0 = int.from_bytes(raw_obj[code_offset + i : code_offset + i + 2], "little")
            if (h0 & 3) == 3:
                w = int.from_bytes(raw_obj[code_offset + i : code_offset + i + 4], "little")
                if (w & 0x7F) == 0x63:  # BRANCH (`bge` <-> `blt` via bit 12)
                    raw_obj[code_offset + i : code_offset + i + 4] = (w ^ (1 << 12)).to_bytes(4, "little")
                    return
                i += 4
            else:
                i += 2
        raise AssertionError(f"{arch} BRANCH (0x63) not found in clamp_i32")
    if arch == "thumbv7em":
        i = 0
        while i + 2 <= code_size:
            hw1 = int.from_bytes(raw_obj[code_offset + i : code_offset + i + 2], "little")
            top5 = (hw1 >> 11) & 31
            if top5 in (0x1D, 0x1E, 0x1F) and i + 4 <= code_size:
                hw2 = int.from_bytes(raw_obj[code_offset + i + 2 : code_offset + i + 4], "little")
                if (hw1 & 0xF800) == 0xF000 and (hw2 & 0xD000) == 0x8000 and ((hw1 >> 6) & 0xF) < 14:
                    raw_obj[code_offset + i : code_offset + i + 2] = (hw1 ^ (1 << 6)).to_bytes(2, "little")
                    return
                i += 4
            else:
                i += 2
        raise AssertionError("thumbv7em B<c>.W not found in clamp_i32")
    raise AssertionError(f"unexpected arch {arch}")


def flip_narrow_sign_load_in_obj(arch: str, raw_obj: bytearray, code_offset: int, code_size: int) -> None:
    """Flip narrow sign-extending <-> zero-extending load/ext inside `load_sum_u8_i8` for `arch`."""
    if arch == "aarch64":
        for i in range(0, code_size - 3, 4):
            w = int.from_bytes(raw_obj[code_offset + i : code_offset + i + 4], "little")
            if (w & 0xFF000000) == 0x39000000 and ((w >> 22) & 3) >= 1 and ((w >> 10) & 0xFFF) == 1:
                opc = (w >> 22) & 3
                new_opc = 2 if opc == 1 else 1
                nw = (w & ~(3 << 22)) | (new_opc << 22)
                raw_obj[code_offset + i : code_offset + i + 4] = nw.to_bytes(4, "little")
                return
        raise AssertionError("aarch64 ldrsb/ldrb [p+1] not found in load_sum_u8_i8")
    if arch == "x86_64":
        for i in range(code_size - 1):
            if raw_obj[code_offset + i] == 0x0F and raw_obj[code_offset + i + 1] == 0xBE:
                raw_obj[code_offset + i + 1] = 0xB6  # movsx -> movzx
                return
        raise AssertionError("x86_64 movsx (0f be) not found in load_sum_u8_i8")
    if arch in ("riscv64", "riscv32"):
        i = 0
        hit = False
        while i + 4 <= code_size:
            h0 = int.from_bytes(raw_obj[code_offset + i : code_offset + i + 2], "little")
            if (h0 & 3) == 3:
                w = int.from_bytes(raw_obj[code_offset + i : code_offset + i + 4], "little")
                if (w & 0x7F) == 0x03 and ((w >> 12) & 7) == 4 and ((w >> 20) & 0xFFF) == 0:
                    raw_obj[code_offset + i : code_offset + i + 4] = (w ^ (4 << 12)).to_bytes(4, "little")
                    hit = True
                elif (w & 0x7F) == 0x13 and ((w >> 12) & 7) == 7 and ((w >> 20) & 0xFFF) == 255:
                    rd = (w >> 7) & 31
                    rs1 = (w >> 15) & 31
                    nw = 0x13 | (rd << 7) | (rs1 << 15)
                    raw_obj[code_offset + i : code_offset + i + 4] = nw.to_bytes(4, "little")
                i += 4
            else:
                i += 2
        assert hit, f"{arch} lbu 0(p) not found in load_sum_u8_i8"
        return
    if arch == "thumbv7em":
        for i in range(0, code_size - 3, 2):
            hw1 = int.from_bytes(raw_obj[code_offset + i : code_offset + i + 2], "little")
            if hw1 == 0xFA4F:  # sxtb.w -> uxtb.w
                raw_obj[code_offset + i : code_offset + i + 2] = (0xFA5F).to_bytes(2, "little")
                return
        raise AssertionError("thumbv7em sxtb.w (0xfa4f) not found in load_sum_u8_i8")
    raise AssertionError(f"unexpected arch {arch}")


def mutate_store_offset_in_obj(arch: str, raw_obj: bytearray, code_offset: int, code_size: int) -> None:
    """Mutate byte-store offset `p+1` -> `p+2` inside `store_load_overlap_u32` for `arch`."""
    if arch == "aarch64":
        for i in range(0, code_size - 3, 4):
            w = int.from_bytes(raw_obj[code_offset + i : code_offset + i + 4], "little")
            if (w & 0xFFC00000) == 0x39000000 and ((w >> 10) & 0xFFF) == 1:
                nw = (w & ~(0xFFF << 10)) | (2 << 10)
                raw_obj[code_offset + i : code_offset + i + 4] = nw.to_bytes(4, "little")
                return
        raise AssertionError("aarch64 strb [p+1] not found in store_load_overlap_u32")
    if arch == "x86_64":
        for i in range(code_size - 2):
            b0 = raw_obj[code_offset + i]
            modrm = raw_obj[code_offset + i + 1]
            d8 = raw_obj[code_offset + i + 2]
            if b0 in (0x88, 0xC6) and ((modrm >> 6) & 3) == 1 and (modrm & 7) != 4 and d8 == 1:
                raw_obj[code_offset + i + 2] = 2
                return
        raise AssertionError("x86_64 byte store [p+1] not found in store_load_overlap_u32")
    if arch in ("riscv64", "riscv32"):
        i = 0
        while i + 4 <= code_size:
            h0 = int.from_bytes(raw_obj[code_offset + i : code_offset + i + 2], "little")
            if (h0 & 3) == 3:
                w = int.from_bytes(raw_obj[code_offset + i : code_offset + i + 4], "little")
                if (w & 0x7F) == 0x23 and ((w >> 12) & 7) == 0 and ((w >> 7) & 0x1F) == 1:
                    nw = (w & ~(0x1F << 7)) | (2 << 7)
                    raw_obj[code_offset + i : code_offset + i + 4] = nw.to_bytes(4, "little")
                    return
                i += 4
            else:
                i += 2
        raise AssertionError(f"{arch} sb 1(p) not found in store_load_overlap_u32")
    if arch == "thumbv7em":
        for i in range(0, code_size - 3, 2):
            hw1 = int.from_bytes(raw_obj[code_offset + i : code_offset + i + 2], "little")
            hw2 = int.from_bytes(raw_obj[code_offset + i + 2 : code_offset + i + 4], "little")
            if (hw1 & 0xFFF0) == 0xF880 and (hw2 & 0xFFF) == 1:
                raw_obj[code_offset + i + 2 : code_offset + i + 4] = ((hw2 & 0xF000) | 2).to_bytes(2, "little")
                return
        raise AssertionError("thumbv7em strb.w [p+1] not found in store_load_overlap_u32")
    raise AssertionError(f"unexpected arch {arch}")


def mutate_swap_post_state_in_obj(arch: str, raw_obj: bytearray, code_offset: int, code_size: int) -> None:
    """Mutate ONLY post-state memory (`p+4` write) inside `swap_pair_i32` while keeping return value identical."""
    if arch == "aarch64":
        for i in range(0, code_size - 3, 4):
            w = int.from_bytes(raw_obj[code_offset + i : code_offset + i + 4], "little")
            if (w & 0xFFC00000) == 0x29000000:
                rt1 = w & 31
                nw = (w & ~(31 << 10)) | (rt1 << 10)
                raw_obj[code_offset + i : code_offset + i + 4] = nw.to_bytes(4, "little")
                return
            if (w & 0xFFC00000) == 0xB9000000 and ((w >> 10) & 0xFFF) == 1:
                nw = w & ~(0xFFF << 10)
                raw_obj[code_offset + i : code_offset + i + 4] = nw.to_bytes(4, "little")
                return
        raise AssertionError("aarch64 stp/str [p+4] not found in swap_pair_i32")
    if arch == "x86_64":
        for i in range(code_size - 2):
            if raw_obj[code_offset + i] == 0x89 and ((raw_obj[code_offset + i + 1] >> 6) & 3) == 1 and raw_obj[code_offset + i + 2] == 4:
                raw_obj[code_offset + i + 2] = 0
                return
        raise AssertionError("x86_64 mov [p+4], r not found in swap_pair_i32")
    if arch in ("riscv64", "riscv32"):
        i = 0
        while i + 4 <= code_size:
            h0 = int.from_bytes(raw_obj[code_offset + i : code_offset + i + 2], "little")
            if (h0 & 3) == 3:
                w = int.from_bytes(raw_obj[code_offset + i : code_offset + i + 4], "little")
                if (w & 0x7F) == 0x23 and ((w >> 12) & 7) == 2 and ((w >> 7) & 0x1F) == 4:
                    nw = w & ~(0x1F << 7)
                    raw_obj[code_offset + i : code_offset + i + 4] = nw.to_bytes(4, "little")
                    return
                i += 4
            else:
                i += 2
        raise AssertionError(f"{arch} sw 4(p) not found in swap_pair_i32")
    if arch == "thumbv7em":
        for i in range(0, code_size - 3, 2):
            hw1 = int.from_bytes(raw_obj[code_offset + i : code_offset + i + 2], "little")
            hw2 = int.from_bytes(raw_obj[code_offset + i + 2 : code_offset + i + 4], "little")
            if (hw1 & 0xFFF0) == 0xF8C0 and (hw2 & 0xFFF) == 4:
                raw_obj[code_offset + i + 2 : code_offset + i + 4] = (hw2 & 0xF000).to_bytes(2, "little")
                return
        raise AssertionError("thumbv7em str.w [p+4] not found in swap_pair_i32")
    raise AssertionError(f"unexpected arch {arch}")


def clear_elf32_arm_thumb_lsb(raw_obj: bytearray, sym_name: str) -> None:
    """Clear Thumb bit 0 (`st_value &= ~1`) on ELF32 `STT_FUNC` symbol `sym_name`."""
    e_shoff = int.from_bytes(raw_obj[32:36], "little")
    e_shentsize = int.from_bytes(raw_obj[46:48], "little")
    e_shnum = int.from_bytes(raw_obj[48:50], "little")
    patched = False
    for si in range(e_shnum):
        sb = e_shoff + si * e_shentsize
        sh_type = int.from_bytes(raw_obj[sb + 4 : sb + 8], "little")
        if sh_type != 2:
            continue
        sh_offset = int.from_bytes(raw_obj[sb + 16 : sb + 20], "little")
        sh_size = int.from_bytes(raw_obj[sb + 20 : sb + 24], "little")
        sh_link = int.from_bytes(raw_obj[sb + 24 : sb + 28], "little")
        sh_entsize = int.from_bytes(raw_obj[sb + 36 : sb + 40], "little")
        str_sb = e_shoff + sh_link * e_shentsize
        str_off = int.from_bytes(raw_obj[str_sb + 16 : str_sb + 20], "little")
        str_sz = int.from_bytes(raw_obj[str_sb + 20 : str_sb + 24], "little")
        strtab = raw_obj[str_off : str_off + str_sz]
        count = sh_size // sh_entsize
        for idx in range(1, count):
            off = sh_offset + idx * sh_entsize
            st_name = int.from_bytes(raw_obj[off : off + 4], "little")
            st_value = int.from_bytes(raw_obj[off + 4 : off + 8], "little")
            st_info = raw_obj[off + 12]
            if (st_info & 15) == 2 and 0 <= st_name < len(strtab):
                end = strtab.find(b"\x00", st_name)
                if end < 0:
                    end = len(strtab)
                nm = strtab[st_name:end].decode("utf-8", errors="ignore")
                if nm == sym_name:
                    assert (st_value & 1) == 1, f"expected Thumb LSB=1 on `{sym_name}`"
                    raw_obj[off + 4 : off + 8] = (st_value & ~1).to_bytes(4, "little")
                    patched = True
    assert patched, f"ELF32 ARM STT_FUNC symbol `{sym_name}` not found"


def main() -> int:
    kova = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else "/tmp/kova")
    if not os.path.isfile(kova):
        print(f"ERR: kova binary not found at `{kova}`", file=sys.stderr)
        return 1

    orig_z3 = shutil.which("z3")
    z3free_env = build_z3free_env(kova)
    print(f"[Z3-FREE ENV] scrubbed PATH verified: shutil.which('z3') -> {shutil.which('z3', path=z3free_env['PATH'])}")

    total_pos = 0
    total_neg = 0

    with tempfile.TemporaryDirectory(prefix="kova_z3free_5isa_") as tmp:
        kir64_path = os.path.join(tmp, "leaf64.kir")
        kir32_path = os.path.join(tmp, "leaf32.kir")
        with open(kir64_path, "w", encoding="utf-8") as f:
            f.write(LEAF_KIR_64)
        with open(kir32_path, "w", encoding="utf-8") as f:
            f.write(LEAF_KIR_32)

        obj_paths: dict[str, str] = {}
        kir_for_tgt: dict[str, str] = {}
        bundles: dict[tuple[str, str], str] = {}

        # ------------------------------------------------------------------
        # POSITIVE MATRIX: ALL 9 targets (5 ISAs × 3 Object Formats)
        # ------------------------------------------------------------------
        for tgt, want_arch, want_fmt, is_32bit, extra_ovf, ext in TARGETS:
            kp = kir32_path if is_32bit else kir64_path
            kir_for_tgt[tgt] = kp
            op = os.path.join(tmp, f"leaf_{tgt}{ext}")
            obj_paths[tgt] = op
            bp_max = os.path.join(tmp, f"{tgt}_max_u8.cert.v2.json")
            t0 = time.perf_counter()
            cproc = run_cmd(
                [
                    kova,
                    "compile",
                    kp,
                    tgt,
                    op,
                    "-O3",
                    "--verify-mc-cert",
                    bp_max,
                    "--verify-mc-fn",
                    "max_u8",
                ],
                z3free_env,
            )
            compile_ms = (time.perf_counter() - t0) * 1000.0
            if cproc.returncode != 0:
                print(f"FAIL Positive compile --verify-mc-cert ({tgt}):\n{cproc.stderr or cproc.stdout}", file=sys.stderr)
                return 2

            b_max_data = json.load(open(bp_max, "r", encoding="utf-8"))
            assert b_max_data["schema"] == "kova-mc-cert-v2"
            assert b_max_data["arch"] == want_arch and b_max_data["format"] == want_fmt
            assert b_max_data["independent_replay"] is True and b_max_data["z3_used"] is False
            assert reseal_v2_bundle(b_max_data)["bundle_sha256"] == b_max_data["bundle_sha256"], (
                f"reseal_v2_bundle SHA-256 mismatch on {tgt}!"
            )
            bundles[(tgt, "max_u8")] = bp_max

            base_fns = COMMON_FNS_32 if is_32bit else COMMON_FNS_64
            fns_for_tgt = list(base_fns) + list(extra_ovf)
            for fn_name in fns_for_tgt:
                bp = bp_max if fn_name == "max_u8" else os.path.join(tmp, f"{tgt}_{fn_name}.cert.v2.json")
                if fn_name != "max_u8":
                    ep = run_cmd(
                        [kova, "verify-obj", op, "--fn", fn_name, "--kir", kp, "--emit-cert", bp],
                        z3free_env,
                    )
                    if ep.returncode != 0:
                        print(f"FAIL Positive --emit-cert {tgt} {fn_name}:\n{ep.stderr or ep.stdout}", file=sys.stderr)
                        return 2
                    bundles[(tgt, fn_name)] = bp
                t_r = time.perf_counter()
                rp = run_cmd(
                    [kova, "verify-obj", "--replay-cert", bp, op, "--fn", fn_name, "--kir", kp, "--json"],
                    z3free_env,
                )
                dt_r = (time.perf_counter() - t_r) * 1000.0
                if rp.returncode != 0:
                    print(f"FAIL Positive --replay-cert {tgt} {fn_name}:\n{rp.stderr or rp.stdout}", file=sys.stderr)
                    return 2
                rj = json.loads(rp.stdout)
                assert rj["schema"] == "kova-mc-cert-v2"
                assert rj["verdict"] == "RefinedMachineCode"
                assert rj["endpoint"] == "machine_code_replayed"
                assert rj["arch"] == want_arch and rj["format"] == want_fmt
                assert rj["independent_replay"] is True
                assert rj["sat_witness_verified"] is True
                assert rj["unsat_cert_verified"] is True
                assert rj["z3_used"] is False
                assert rj["cert_steps"] > 0
                total_pos += 1
                extra_s = f"compile+prove={compile_ms:.1f}ms, " if fn_name == "max_u8" else ""
                print(
                    f"  [PASS] {tgt:<15} {fn_name:<18} ({rj['code_size']:>3}B): {extra_s}"
                    f"replay={dt_r:>5.1f}ms, cert={os.path.getsize(bp):>6}B, steps={rj['cert_steps']:>4} ({rj['cert_kind']}), z3=false"
                )

        # ------------------------------------------------------------------
        # ADVERSARIAL NEGATIVE CONTROLS ACROSS ALL 5 ISAs & 3 OBJECT FORMATS
        # ------------------------------------------------------------------
        rep_targets = (
            ("aarch64-macos", "aarch64"),
            ("aarch64-windows", "aarch64"),
            ("x86_64-linux", "x86_64"),
            ("x86_64-windows", "x86_64"),
            ("riscv64-linux", "riscv64"),
            ("riscv32", "riscv32"),
            ("thumbv7em", "thumbv7em"),
        )

        # NEG-1: Legacy `kova-mc-receipt-v1` REJECTED by `--replay-cert` across all 5 ISAs!
        for tgt, arch in rep_targets:
            op = obj_paths[tgt]
            kp = kir_for_tgt[tgt]
            v1_path = os.path.join(tmp, f"{tgt}_v1.receipt.json")
            if orig_z3:
                v1_gen = run_cmd(
                    [kova, "verify-obj", op, "--fn", "max_u8", "--kir", kp, "--receipt", v1_path],
                    dict(os.environ),
                )
                if v1_gen.returncode != 0:
                    print(f"FAIL Neg-1 setup v1 ({tgt}):\n{v1_gen.stderr or v1_gen.stdout}", file=sys.stderr)
                    return 2
                v1_chk = run_cmd(
                    [kova, "verify-obj", "--check-receipt", v1_path, op, "--kir", kp],
                    z3free_env,
                )
                assert v1_chk.returncode == 0, f"expected legacy --check-receipt pass on {tgt}: {v1_chk.stderr}"
            else:
                with open(v1_path, "w", encoding="utf-8") as f:
                    json.dump(
                        {"schema": "kova-mc-receipt-v1", "endpoint": "machine_code", "verdict": "RefinedMachineCode", "symbol": "max_u8"},
                        f,
                    )
            n1 = run_cmd(
                [kova, "verify-obj", "--replay-cert", v1_path, op, "--fn", "max_u8", "--kir", kp, "--json"],
                z3free_env,
            )
            assert n1.returncode != 0, f"FAIL Neg-1 ({tgt}): legacy v1 accepted!"
            n1j = json.loads(n1.stdout)
            assert n1j["independent_replay"] is False and n1j["z3_used"] is False
            assert "kova-mc-receipt-v1" in n1j["detail"]
            total_neg += 1
        print("  [PASS] Neg-1 (legacy v1 receipt rejected across all 5 ISAs / 3 obj formats)")

        # NEG-2: Invalid SAT Witnesses (`kir_assume` violation & `kir_trap` trigger, re-sealed!)
        for tgt, arch in rep_targets:
            op = obj_paths[tgt]
            kp = kir_for_tgt[tgt]
            b_grd = json.load(open(bundles[(tgt, "max_u8_guarded")], "r", encoding="utf-8"))
            b_grd["sat_witness_dec"] = ["300", "0"]
            p_a = os.path.join(tmp, f"neg2a_{tgt}.json")
            json.dump(reseal_v2_bundle(b_grd), open(p_a, "w", encoding="utf-8"))
            r_a = run_cmd(
                [kova, "verify-obj", "--replay-cert", p_a, op, "--fn", "max_u8_guarded", "--kir", kp, "--json"],
                z3free_env,
            )
            assert r_a.returncode != 0 and json.loads(r_a.stdout)["sat_witness_verified"] is False
            total_neg += 1

            b_asrt = json.load(open(bundles[(tgt, "assert_trap_leaf")], "r", encoding="utf-8"))
            b_asrt["sat_witness_dec"] = ["0"]
            p_t = os.path.join(tmp, f"neg2t_{tgt}.json")
            json.dump(reseal_v2_bundle(b_asrt), open(p_t, "w", encoding="utf-8"))
            r_t = run_cmd(
                [kova, "verify-obj", "--replay-cert", p_t, op, "--fn", "assert_trap_leaf", "--kir", kp, "--json"],
                z3free_env,
            )
            assert r_t.returncode != 0 and json.loads(r_t.stdout)["sat_witness_verified"] is False
            total_neg += 1
        print("  [PASS] Neg-2 (invalid SAT witnesses [kir_assume + kir_trap], re-sealed, rejected across all 5 ISAs)")

        # NEG-3: Cross-Query Replay Attack (`max_u8` v2 cert -> `clamp_i32`, raw + spliced/re-sealed!)
        for tgt, arch in rep_targets:
            op = obj_paths[tgt]
            kp = kir_for_tgt[tgt]
            r_raw = run_cmd(
                [kova, "verify-obj", "--replay-cert", bundles[(tgt, "max_u8")], op, "--fn", "clamp_i32", "--kir", kp, "--json"],
                z3free_env,
            )
            assert r_raw.returncode != 0 and json.loads(r_raw.stdout)["independent_replay"] is False
            total_neg += 1

            b_clamp = json.load(open(bundles[(tgt, "clamp_i32")], "r", encoding="utf-8"))
            b_max = json.load(open(bundles[(tgt, "max_u8")], "r", encoding="utf-8"))
            b_clamp["unsat_cert"] = b_max["unsat_cert"]
            p_sp = os.path.join(tmp, f"neg3_splice_{tgt}.json")
            json.dump(reseal_v2_bundle(b_clamp), open(p_sp, "w", encoding="utf-8"))
            r_sp = run_cmd(
                [kova, "verify-obj", "--replay-cert", p_sp, op, "--fn", "clamp_i32", "--kir", kp, "--json"],
                z3free_env,
            )
            assert r_sp.returncode != 0 and json.loads(r_sp.stdout)["unsat_cert_verified"] is False
            total_neg += 1
        print("  [PASS] Neg-3 (cross-query max_u8->clamp_i32 replay, raw+spliced/re-sealed, rejected across all 5 ISAs)")

        # NEG-4: 1-Bit Machine-Code Flip in `.o`/`.obj` (`clamp_i32` branch condition), raw + re-sealed!
        for tgt, arch in rep_targets:
            op = obj_paths[tgt]
            kp = kir_for_tgt[tgt]
            b_cl = json.load(open(bundles[(tgt, "clamp_i32")], "r", encoding="utf-8"))
            raw_obj = bytearray(open(op, "rb").read())
            flip_branch_bit_in_obj(arch, raw_obj, b_cl["code_offset"], b_cl["code_size"])
            tamp_op = os.path.join(tmp, f"neg4_tamp_{tgt}.bin")
            open(tamp_op, "wb").write(raw_obj)

            r_raw = run_cmd(
                [kova, "verify-obj", "--replay-cert", bundles[(tgt, "clamp_i32")], tamp_op, "--fn", "clamp_i32", "--kir", kp, "--json"],
                z3free_env,
            )
            assert r_raw.returncode != 0 and json.loads(r_raw.stdout)["independent_replay"] is False
            total_neg += 1

            b_rs = dict(b_cl)
            b_rs["object_sha256"] = hashlib.sha256(bytes(raw_obj)).hexdigest()
            b_rs["code_sha256"] = hashlib.sha256(
                bytes(raw_obj[b_cl["code_offset"] : b_cl["code_offset"] + b_cl["code_size"]])
            ).hexdigest()
            p_rs = os.path.join(tmp, f"neg4_reseal_{tgt}.json")
            json.dump(reseal_v2_bundle(b_rs), open(p_rs, "w", encoding="utf-8"))
            r_rs = run_cmd(
                [kova, "verify-obj", "--replay-cert", p_rs, tamp_op, "--fn", "clamp_i32", "--kir", kp, "--json"],
                z3free_env,
            )
            assert r_rs.returncode != 0 and json.loads(r_rs.stdout)["unsat_cert_verified"] is False
            total_neg += 1
        print("  [PASS] Neg-4 (1-bit .o/.obj branch flip on clamp_i32, raw+re-sealed, rejected across all 5 ISAs)")

        # NEG-5: Corrupted Single LRAT Step (raw & freshly re-sealed) across all 5 ISAs!
        for tgt, arch in rep_targets:
            op = obj_paths[tgt]
            kp = kir_for_tgt[tgt]
            corr = json.load(open(bundles[(tgt, "clamp_i32")], "r", encoding="utf-8"))
            lsteps = corr["unsat_cert"]["lrat_steps"]
            assert len(lsteps) > 0
            lsteps[-1][3] = lsteps[-1][3][:-1] if len(lsteps[-1][3]) > 1 else [1]
            p_raw = os.path.join(tmp, f"neg5_raw_{tgt}.json")
            json.dump(corr, open(p_raw, "w", encoding="utf-8"))
            r_raw = run_cmd(
                [kova, "verify-obj", "--replay-cert", p_raw, op, "--fn", "clamp_i32", "--kir", kp, "--json"],
                z3free_env,
            )
            assert r_raw.returncode != 0
            total_neg += 1

            p_rs = os.path.join(tmp, f"neg5_reseal_{tgt}.json")
            json.dump(reseal_v2_bundle(corr), open(p_rs, "w", encoding="utf-8"))
            r_rs = run_cmd(
                [kova, "verify-obj", "--replay-cert", p_rs, op, "--fn", "clamp_i32", "--kir", kp, "--json"],
                z3free_env,
            )
            assert r_rs.returncode != 0 and json.loads(r_rs.stdout)["unsat_cert_verified"] is False
            total_neg += 1
        print("  [PASS] Neg-5 (corrupted single LRAT clause step, raw+re-sealed, rejected across all 5 ISAs)")

        # NEG-6: Target-ISA Mismatch across all 5 ISAs (raw + header-forged/re-sealed!)
        isa_pairs = (
            ("aarch64-macos", "x86_64-linux"),
            ("x86_64-linux", "riscv64-linux"),
            ("riscv64-linux", "aarch64-windows"),
            ("riscv32", "thumbv7em"),
            ("thumbv7em", "riscv32"),
        )
        for src_tgt, dst_tgt in isa_pairs:
            dst_op = obj_paths[dst_tgt]
            dst_kp = kir_for_tgt[dst_tgt]
            r_raw = run_cmd(
                [kova, "verify-obj", "--replay-cert", bundles[(src_tgt, "clamp_i32")], dst_op, "--fn", "clamp_i32", "--kir", dst_kp, "--json"],
                z3free_env,
            )
            assert r_raw.returncode != 0 and json.loads(r_raw.stdout)["independent_replay"] is False
            total_neg += 1

            b_dst = json.load(open(bundles[(dst_tgt, "clamp_i32")], "r", encoding="utf-8"))
            b_src = json.load(open(bundles[(src_tgt, "clamp_i32")], "r", encoding="utf-8"))
            b_dst["unsat_cert"] = b_src["unsat_cert"]
            p_isa = os.path.join(tmp, f"neg6_isa_{src_tgt}_to_{dst_tgt}.json")
            json.dump(reseal_v2_bundle(b_dst), open(p_isa, "w", encoding="utf-8"))
            r_isa = run_cmd(
                [kova, "verify-obj", "--replay-cert", p_isa, dst_op, "--fn", "clamp_i32", "--kir", dst_kp, "--json"],
                z3free_env,
            )
            assert r_isa.returncode != 0 and json.loads(r_isa.stdout)["unsat_cert_verified"] is False
            total_neg += 1
        print("  [PASS] Neg-6 (target-ISA mismatch across all 5 ISAs, raw+forged/re-sealed, rejected)")

        # NEG-7: SysV x86_64 <-> Win64 PE-COFF ABI Mismatch (3-Tier: raw, hash-forged, AND ABI-swapped machine bytes!)
        for src_tgt, dst_tgt in (("x86_64-linux", "x86_64-windows"), ("x86_64-windows", "x86_64-linux")):
            dst_op = obj_paths[dst_tgt]
            # Tier A: Raw cross-ABI cert rejected
            r_raw = run_cmd(
                [kova, "verify-obj", "--replay-cert", bundles[(src_tgt, "max_u8")], dst_op, "--fn", "max_u8", "--kir", kir64_path, "--json"],
                z3free_env,
            )
            assert r_raw.returncode != 0 and json.loads(r_raw.stdout)["independent_replay"] is False
            total_neg += 1

            # Tier B: Hash-forged bundle keeping source ABI/format (`elf64` vs `pecoff`) + re-sealed -> REJECTED!
            b_src = json.load(open(bundles[(src_tgt, "max_u8")], "r", encoding="utf-8"))
            b_dst = json.load(open(bundles[(dst_tgt, "max_u8")], "r", encoding="utf-8"))
            b_hash_forge = dict(b_src)
            b_hash_forge["object_sha256"] = b_dst["object_sha256"]
            b_hash_forge["code_sha256"] = b_dst["code_sha256"]
            b_hash_forge["code_offset"] = b_dst["code_offset"]
            b_hash_forge["code_size"] = b_dst["code_size"]
            p_hf = os.path.join(tmp, f"neg7_hf_{src_tgt}_to_{dst_tgt}.json")
            json.dump(reseal_v2_bundle(b_hash_forge), open(p_hf, "w", encoding="utf-8"))
            r_hf = run_cmd(
                [kova, "verify-obj", "--replay-cert", p_hf, dst_op, "--fn", "max_u8", "--kir", kir64_path, "--json"],
                z3free_env,
            )
            assert r_hf.returncode != 0 and json.loads(r_hf.stdout)["independent_replay"] is False
            total_neg += 1

            # Tier C: Transplant src_tgt's ACTUAL machine-code bytes (SysV `rdi/rsi` into Win64 PE-COFF `.obj`
            # AND Win64 `rcx/rdx` into SysV ELF64 `.o`), re-seal header+hashes with src_tgt's genuine `unsat_cert`!
            # MUST FAIL CLOSED (Win64 rejects SysV callee-saved rdi/rsi; SysV rejects uninitialized Win64 rcx/rdx)!
            src_raw = open(obj_paths[src_tgt], "rb").read()
            src_code = src_raw[b_src["code_offset"] : b_src["code_offset"] + b_src["code_size"]]
            dst_raw = bytearray(open(dst_op, "rb").read())
            dst_off = b_dst["code_offset"]
            dst_sz = b_dst["code_size"]
            src_hex = b_src["code_hex_items"]
            if len(src_code) > dst_sz:
                # Strip SysV balanced `push rbp; mov rbp, rsp; sub rsp, N` (8B) & `add rsp, N; pop rbp` (5B)
                # around the identical 13B SysV body + 1B `ret` so the pure SysV `rdi/rsi` body fits in 14B!
                assert src_code[:4] == b"\x55\x48\x89\xe5" and src_code[-2:] == b"\x5d\xc3"
                src_code = src_code[8:-6] + b"\xc3"
                src_hex = b_src["code_hex_items"][3:-3] + ["c3"]
            assert len(src_code) <= dst_sz, f"unexpected span mismatch {len(src_code)} > {dst_sz}"
            dst_raw[dst_off : dst_off + len(src_code)] = src_code
            for pad_i in range(len(src_code), dst_sz):
                dst_raw[dst_off + pad_i] = 0x90  # trailing NOPs stripped by extractor
            swap_op = os.path.join(tmp, f"neg7_swap_{src_tgt}_in_{dst_tgt}.bin")
            open(swap_op, "wb").write(dst_raw)

            b_swap = dict(b_dst)
            b_swap["object_sha256"] = hashlib.sha256(bytes(dst_raw)).hexdigest()
            b_swap["code_sha256"] = hashlib.sha256(src_code).hexdigest()
            b_swap["code_size"] = len(src_code)
            b_swap["code_hex_items"] = src_hex
            b_swap["unsat_cert"] = b_src["unsat_cert"]
            p_sw = os.path.join(tmp, f"neg7_swap_{src_tgt}_in_{dst_tgt}.json")
            json.dump(reseal_v2_bundle(b_swap), open(p_sw, "w", encoding="utf-8"))
            r_sw = run_cmd(
                [kova, "verify-obj", "--replay-cert", p_sw, swap_op, "--fn", "max_u8", "--kir", kir64_path, "--json"],
                z3free_env,
            )
            assert r_sw.returncode != 0 and json.loads(r_sw.stdout)["independent_replay"] is False
            total_neg += 1
        print("  [PASS] Neg-7 (SysV x86_64 <-> Win64 PE-COFF 3-tier ABI mismatch incl. byte transplant, rejected)")

        # NEG-8: Bad Thumb LSB=0 (`st_value &= ~1`) on `thumbv7em` ELF32 `STT_FUNC` (raw + re-sealed!)
        arm_op = obj_paths["thumbv7em"]
        arm_raw = bytearray(open(arm_op, "rb").read())
        clear_elf32_arm_thumb_lsb(arm_raw, "clamp_i32")
        bad_lsb_op = os.path.join(tmp, "neg8_bad_thumb_lsb.o")
        open(bad_lsb_op, "wb").write(arm_raw)

        r_lsb_raw = run_cmd(
            [kova, "verify-obj", "--replay-cert", bundles[("thumbv7em", "clamp_i32")], bad_lsb_op, "--fn", "clamp_i32", "--kir", kir32_path, "--json"],
            z3free_env,
        )
        assert r_lsb_raw.returncode != 0 and json.loads(r_lsb_raw.stdout)["independent_replay"] is False
        total_neg += 1

        b_arm = json.load(open(bundles[("thumbv7em", "clamp_i32")], "r", encoding="utf-8"))
        b_arm["object_sha256"] = hashlib.sha256(bytes(arm_raw)).hexdigest()
        p_lsb_rs = os.path.join(tmp, "neg8_bad_thumb_lsb_reseal.json")
        json.dump(reseal_v2_bundle(b_arm), open(p_lsb_rs, "w", encoding="utf-8"))
        r_lsb_rs = run_cmd(
            [kova, "verify-obj", "--replay-cert", p_lsb_rs, bad_lsb_op, "--fn", "clamp_i32", "--kir", kir32_path, "--json"],
            z3free_env,
        )
        assert r_lsb_rs.returncode != 0
        j_lsb = json.loads(r_lsb_rs.stdout)
        assert j_lsb["independent_replay"] is False and "Thumb LSB=1" in j_lsb["detail"]
        total_neg += 1
        print("  [PASS] Neg-8 (bad Thumb LSB=0 on thumbv7em STT_FUNC, raw+re-sealed, rejected fail-closed)")

        # ------------------------------------------------------------------
        # BOUNDED BYTE-WINDOW MEMORY LEAF MATRIX: ALL 9 TARGETS (5 ISAs × 3 FORMATS)
        # ------------------------------------------------------------------
        mem_kir_path = os.path.join(tmp, "mem_leaf.kir")
        with open(mem_kir_path, "w", encoding="utf-8") as f:
            f.write(MEM_LEAF_KIR)

        mem_obj_paths: dict[str, str] = {}
        mem_bundles: dict[tuple[str, str], str] = {}
        for tgt, want_arch, want_fmt, _is32, _ovf, ext in TARGETS:
            op = os.path.join(tmp, f"mem_{tgt}{ext}")
            mem_obj_paths[tgt] = op
            cproc = run_cmd([kova, "compile", mem_kir_path, tgt, op, "-O3"], z3free_env)
            if cproc.returncode != 0:
                print(f"FAIL Memory compile ({tgt}):\n{cproc.stderr or cproc.stdout}", file=sys.stderr)
                return 2
            for fn_name in MEM_FNS:
                bp = os.path.join(tmp, f"mem_{tgt}_{fn_name}.cert.v2.json")
                ep = run_cmd(
                    [kova, "verify-obj", op, "--fn", fn_name, "--kir", mem_kir_path, "--emit-cert", bp],
                    z3free_env,
                )
                if ep.returncode != 0:
                    print(f"FAIL Memory --emit-cert {tgt} {fn_name}:\n{ep.stderr or ep.stdout}", file=sys.stderr)
                    return 2
                mem_bundles[(tgt, fn_name)] = bp
                rp = run_cmd(
                    [kova, "verify-obj", "--replay-cert", bp, op, "--fn", fn_name, "--kir", mem_kir_path, "--json"],
                    z3free_env,
                )
                if rp.returncode != 0:
                    print(f"FAIL Memory --replay-cert {tgt} {fn_name}:\n{rp.stderr or rp.stdout}", file=sys.stderr)
                    return 2
                rj = json.loads(rp.stdout)
                assert rj["schema"] == "kova-mc-cert-v2"
                assert rj["verdict"] == "RefinedMachineCode"
                assert rj["endpoint"] == "machine_code_replayed"
                assert rj["arch"] == want_arch and rj["format"] == want_fmt
                assert rj["independent_replay"] is True and rj["z3_used"] is False
                assert rj["sat_witness_verified"] is True and rj["unsat_cert_verified"] is True
                total_pos += 1
            print(f"  [PASS] MEM {tgt:<15} ({len(MEM_FNS)}/{len(MEM_FNS)} memory leaf fns replayed, 0 Z3)")

        # Also verify `-O0` real hardware stack frame (`stack_scratch_i32`) across all 5 ISAs!
        for tgt, want_arch, want_fmt, ext in (
            ("aarch64-macos", "aarch64", "macho", ".o"),
            ("aarch64-windows", "aarch64", "pecoff", ".obj"),
            ("x86_64-linux", "x86_64", "elf64", ".o"),
            ("x86_64-windows", "x86_64", "pecoff", ".obj"),
            ("riscv64-linux", "riscv64", "elf64", ".o"),
            ("riscv32", "riscv32", "elf32", ".o"),
            ("thumbv7em", "thumbv7em", "elf32", ".o"),
        ):
            op = os.path.join(tmp, f"mem_o0_{tgt}{ext}")
            cproc = run_cmd([kova, "compile", mem_kir_path, tgt, op, "-O0"], z3free_env)
            assert cproc.returncode == 0, f"FAIL -O0 compile {tgt}: {cproc.stderr}"
            bp = os.path.join(tmp, f"mem_o0_{tgt}.cert.v2.json")
            ep = run_cmd(
                [kova, "verify-obj", op, "--fn", "stack_scratch_i32", "--kir", mem_kir_path, "--emit-cert", bp],
                z3free_env,
            )
            assert ep.returncode == 0, f"FAIL -O0 stack_scratch_i32 {tgt}: {ep.stderr or ep.stdout}"
            rp = run_cmd(
                [kova, "verify-obj", "--replay-cert", bp, op, "--fn", "stack_scratch_i32", "--kir", mem_kir_path, "--json"],
                z3free_env,
            )
            assert rp.returncode == 0
            rj = json.loads(rp.stdout)
            assert rj["independent_replay"] is True and rj["z3_used"] is False and rj["arch"] == want_arch and rj["format"] == want_fmt
            total_pos += 1
        print("  [PASS] MEM -O0 stack_scratch_i32 real hardware stack frames verified across all 5 ISAs (7 targets, 0 Z3)")

        # NEG-9: Narrow Sign-vs-Zero Load/Ext Flip (`ldrsb->ldrb`, `movsx->movzx`, `lbu->lb`, `sxtb.w->uxtb.w`), raw + re-sealed!
        for tgt, arch in rep_targets:
            op = mem_obj_paths[tgt]
            bp = mem_bundles[(tgt, "load_sum_u8_i8")]
            b_orig = json.load(open(bp, "r", encoding="utf-8"))
            raw_obj = bytearray(open(op, "rb").read())
            flip_narrow_sign_load_in_obj(arch, raw_obj, b_orig["code_offset"], b_orig["code_size"])
            tamp_op = os.path.join(tmp, f"neg9_signflip_{tgt}.bin")
            open(tamp_op, "wb").write(raw_obj)
            r_raw = run_cmd(
                [kova, "verify-obj", "--replay-cert", bp, tamp_op, "--fn", "load_sum_u8_i8", "--kir", mem_kir_path, "--json"],
                z3free_env,
            )
            assert r_raw.returncode != 0 and json.loads(r_raw.stdout)["independent_replay"] is False
            total_neg += 1

            b_rs = dict(b_orig)
            b_rs["object_sha256"] = hashlib.sha256(bytes(raw_obj)).hexdigest()
            b_rs["code_sha256"] = hashlib.sha256(
                bytes(raw_obj[b_orig["code_offset"] : b_orig["code_offset"] + b_orig["code_size"]])
            ).hexdigest()
            p_rs = os.path.join(tmp, f"neg9_reseal_{tgt}.json")
            json.dump(reseal_v2_bundle(b_rs), open(p_rs, "w", encoding="utf-8"))
            r_rs = run_cmd(
                [kova, "verify-obj", "--replay-cert", p_rs, tamp_op, "--fn", "load_sum_u8_i8", "--kir", mem_kir_path, "--json"],
                z3free_env,
            )
            assert r_rs.returncode != 0 and json.loads(r_rs.stdout)["unsat_cert_verified"] is False
            total_neg += 1
        print("  [PASS] Neg-9 (sign-vs-zero narrow load flip in .o/.obj, raw+re-sealed, rejected across all 5 ISAs)")

        # NEG-10: Store-Offset Mutation (`p+1` -> `p+2` in `store_load_overlap_u32`), raw + re-sealed!
        for tgt, arch in rep_targets:
            op = mem_obj_paths[tgt]
            bp = mem_bundles[(tgt, "store_load_overlap_u32")]
            b_orig = json.load(open(bp, "r", encoding="utf-8"))
            raw_obj = bytearray(open(op, "rb").read())
            mutate_store_offset_in_obj(arch, raw_obj, b_orig["code_offset"], b_orig["code_size"])
            tamp_op = os.path.join(tmp, f"neg10_storeoff_{tgt}.bin")
            open(tamp_op, "wb").write(raw_obj)
            r_raw = run_cmd(
                [kova, "verify-obj", "--replay-cert", bp, tamp_op, "--fn", "store_load_overlap_u32", "--kir", mem_kir_path, "--json"],
                z3free_env,
            )
            assert r_raw.returncode != 0 and json.loads(r_raw.stdout)["independent_replay"] is False
            total_neg += 1

            b_rs = dict(b_orig)
            b_rs["object_sha256"] = hashlib.sha256(bytes(raw_obj)).hexdigest()
            b_rs["code_sha256"] = hashlib.sha256(
                bytes(raw_obj[b_orig["code_offset"] : b_orig["code_offset"] + b_orig["code_size"]])
            ).hexdigest()
            p_rs = os.path.join(tmp, f"neg10_reseal_{tgt}.json")
            json.dump(reseal_v2_bundle(b_rs), open(p_rs, "w", encoding="utf-8"))
            r_rs = run_cmd(
                [kova, "verify-obj", "--replay-cert", p_rs, tamp_op, "--fn", "store_load_overlap_u32", "--kir", mem_kir_path, "--json"],
                z3free_env,
            )
            assert r_rs.returncode != 0 and json.loads(r_rs.stdout)["unsat_cert_verified"] is False
            total_neg += 1
        print("  [PASS] Neg-10 (store-offset p+1->p+2 mutation in .o/.obj, raw+re-sealed, rejected across all 5 ISAs)")

        # NEG-11: Post-State-Only Memory Tamper in `swap_pair_i32` (return value stays identical!), raw + re-sealed!
        for tgt, arch in rep_targets:
            op = mem_obj_paths[tgt]
            bp = mem_bundles[(tgt, "swap_pair_i32")]
            b_orig = json.load(open(bp, "r", encoding="utf-8"))
            raw_obj = bytearray(open(op, "rb").read())
            mutate_swap_post_state_in_obj(arch, raw_obj, b_orig["code_offset"], b_orig["code_size"])
            tamp_op = os.path.join(tmp, f"neg11_postmem_{tgt}.bin")
            open(tamp_op, "wb").write(raw_obj)
            r_raw = run_cmd(
                [kova, "verify-obj", "--replay-cert", bp, tamp_op, "--fn", "swap_pair_i32", "--kir", mem_kir_path, "--json"],
                z3free_env,
            )
            assert r_raw.returncode != 0 and json.loads(r_raw.stdout)["independent_replay"] is False
            total_neg += 1

            b_rs = dict(b_orig)
            b_rs["object_sha256"] = hashlib.sha256(bytes(raw_obj)).hexdigest()
            b_rs["code_sha256"] = hashlib.sha256(
                bytes(raw_obj[b_orig["code_offset"] : b_orig["code_offset"] + b_orig["code_size"]])
            ).hexdigest()
            p_rs = os.path.join(tmp, f"neg11_reseal_{tgt}.json")
            json.dump(reseal_v2_bundle(b_rs), open(p_rs, "w", encoding="utf-8"))
            r_rs = run_cmd(
                [kova, "verify-obj", "--replay-cert", p_rs, tamp_op, "--fn", "swap_pair_i32", "--kir", mem_kir_path, "--json"],
                z3free_env,
            )
            assert r_rs.returncode != 0 and json.loads(r_rs.stdout)["unsat_cert_verified"] is False
            total_neg += 1
        print("  [PASS] Neg-11 (post-state-only swap_pair_i32 memory tamper, raw+re-sealed, rejected across all 5 ISAs)")

    print(
        f"Z3-FREE 5-ISA × 3-OBJECT-FORMAT INDEPENDENT LEAF CERTIFICATE REPLAY SUITE PASS: "
        f"{total_pos} positive (9 targets x 5 ISAs x 3 formats) + {total_neg} adversarial negative controls verified with 0 Z3!"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
