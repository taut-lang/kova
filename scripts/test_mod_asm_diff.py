#!/usr/bin/env python3
"""Wave 22 `kova as` vs `llvm-mc` Byte-Exact Differential Suite + `--verify-abi` Gate.

Verifies byte-for-byte `.text` machine code AND ELF64 relocation equality between
`kova as` and `llvm-mc -filetype=obj` across:
  1. AArch64 (`aarch64-linux`): `mov xN, xzr` / `mov wN, wzr` / `mov xN, sp` / `mov sp, xN`
     and all zero-reg/SP aliases (`cmp`/`cmn`/`tst`/`neg`/`negs`/`mvn`/`add`/`sub`/`adds`/`subs`/
     `and`/`orr`/`eor`/`ands`), `movz`/`movk`/`movn`, branches, PC-relative `adrp`/`:lo12:`,
     system regs, LSE+LL/SC atomics, `.macro`/`.irp`/`.rept`, and keel-style bare-metal HAL.
  2. RISC-V 64 (`riscv64`): RV64I/M/D/Zicsr/RV64A atomics, branches, `la`/`call` relocs, `.macro`/`.irp`.
  3. x86_64 (`x86_64-linux`): GAS AT&T GPR/SIB/REX/RIP-rel, `lock xadd`/`cmpxchg`, SSE2, AVX2.
  4. Fail-closed negative controls: asserts BOTH `kova as` AND `llvm-mc` reject invalid
     SP/XZR combinations and out-of-range immediates (zero silent truncation!).
  5. `kova as --verify-abi <aapcs64|rv64|win64>` positive & negative controls (verifying
     16B stack balance and `d8..d15`, `s0..s11`/`fs0..fs11`, `XMM6..XMM15` save/restore symmetry).
"""

from __future__ import annotations

import argparse
import os
import shutil
import struct
import subprocess
import sys
import tempfile
from typing import Dict, List, Optional, Tuple


def find_llvm_mc() -> Optional[str]:
    direct = shutil.which("llvm-mc")
    if direct:
        return direct
    for cand in (
        "/opt/homebrew/bin/llvm-mc",
        "/opt/homebrew/opt/llvm/bin/llvm-mc",
        "/usr/local/opt/llvm/bin/llvm-mc",
        "/usr/bin/llvm-mc",
    ):
        if os.path.isfile(cand) and os.access(cand, os.X_OK):
            return cand
    return None


def parse_elf64_text_and_relocs(obj_path: str) -> Tuple[bytes, List[Tuple[int, int, str, int]]]:
    """Parse ELF64 `.text` bytes and `.rela.text` records `(r_offset, r_type, sym_name, r_addend)`."""
    raw = open(obj_path, "rb").read()
    assert raw[:4] == b"\x7fELF" and raw[4] == 2 and raw[5] == 1, f"{obj_path}: not little-endian ELF64"
    e_shoff = struct.unpack_from("<Q", raw, 40)[0]
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", raw, 58)

    def shdr(idx: int) -> Tuple[int, int, int, int, int, int, int, int, int, int]:
        return struct.unpack_from("<IIQQQQIIQQ", raw, e_shoff + idx * e_shentsize)

    shstr = shdr(e_shstrndx)
    shstr_bytes = raw[shstr[4] : shstr[4] + shstr[5]]

    def cstr(blob: bytes, off: int) -> str:
        end = blob.find(b"\x00", off)
        return blob[off : end if end >= 0 else len(blob)].decode("utf-8", errors="replace")

    secs: Dict[str, Tuple[int, int, int, int, int, int, int, int, int, int]] = {}
    sec_names_by_idx: Dict[int, str] = {}
    for i in range(e_shnum):
        h = shdr(i)
        nm = cstr(shstr_bytes, h[0])
        secs[nm] = h
        sec_names_by_idx[i] = nm

    assert ".text" in secs, f"{obj_path}: missing `.text` section"
    th = secs[".text"]
    text_bytes = raw[th[4] : th[4] + th[5]]

    relocs: List[Tuple[int, int, str, int]] = []
    if ".rela.text" in secs:
        rh = secs[".rela.text"]
        symtab_idx = rh[6]  # sh_link
        sym_h = shdr(symtab_idx)
        str_h = shdr(sym_h[6])
        sym_raw = raw[sym_h[4] : sym_h[4] + sym_h[5]]
        str_raw = raw[str_h[4] : str_h[4] + str_h[5]]
        sym_entsz = sym_h[9] if sym_h[9] > 0 else 24

        def sym_name(sidx: int) -> str:
            st_name, st_info, _st_other, st_shndx, st_value, _st_size = struct.unpack_from(
                "<IBBHQQ", sym_raw, sidx * sym_entsz
            )
            nm = cstr(str_raw, st_name)
            if nm:
                return nm
            if (st_info & 0x0F) == 3 and st_shndx in sec_names_by_idx:
                return sec_names_by_idx[st_shndx]
            return f"<sym#{sidx}@{st_value}>"

        rela_entsz = rh[9] if rh[9] > 0 else 24
        n_rel = rh[5] // rela_entsz
        for ri in range(n_rel):
            r_off, r_info, r_addend = struct.unpack_from("<QQq", raw, rh[4] + ri * rela_entsz)
            r_sym = r_info >> 32
            r_type = r_info & 0xFFFFFFFF
            relocs.append((r_off, r_type, sym_name(r_sym), r_addend))
    return text_bytes, relocs


def run_checked(cmd: List[str]) -> subprocess.CompletedProcess:
    p = subprocess.run(cmd, capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError(
            f"Command failed (rc={p.returncode}): {' '.join(cmd)}\nSTDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}"
        )
    return p


def diff_one_corpus(
    kova: str,
    llvm_mc: str,
    tmp: str,
    name: str,
    kova_target: str,
    mc_triple: str,
    mc_mattr: str,
    asm_src: str,
    check_relocs: bool = True,
) -> int:
    s_path = os.path.join(tmp, f"{name}.S")
    kova_o = os.path.join(tmp, f"{name}.kova.o")
    mc_o = os.path.join(tmp, f"{name}.mc.o")
    with open(s_path, "w", encoding="utf-8") as f:
        f.write(asm_src)

    run_checked([kova, "as", s_path, kova_target, kova_o])
    mc_cmd = [llvm_mc, f"-triple={mc_triple}", "-filetype=obj", s_path, "-o", mc_o]
    if mc_mattr:
        mc_cmd.insert(2, f"-mattr={mc_mattr}")
    run_checked(mc_cmd)

    k_text, k_relocs = parse_elf64_text_and_relocs(kova_o)
    m_text, m_relocs = parse_elf64_text_and_relocs(mc_o)

    if k_text != m_text:
        # Find exact first byte/word mismatch for clear diagnostics
        min_n = min(len(k_text), len(m_text))
        diff_at = min_n
        for idx in range(min_n):
            if k_text[idx] != m_text[idx]:
                diff_at = idx
                break
        raise AssertionError(
            f"[{name}] `.text` byte mismatch at offset 0x{diff_at:x} "
            f"(kova={len(k_text)}B vs llvm-mc={len(m_text)}B)!\n"
            f"  kova   : {k_text[max(0, diff_at - 8) : diff_at + 16].hex()}\n"
            f"  llvm-mc: {m_text[max(0, diff_at - 8) : diff_at + 16].hex()}"
        )
    if check_relocs and k_relocs != m_relocs:
        raise AssertionError(
            f"[{name}] `.rela.text` mismatch!\n  kova   : {k_relocs}\n  llvm-mc: {m_relocs}"
        )
    print(f"  [BYTE-EXACT] {name}: {len(k_text)}B `.text`, {len(k_relocs)} reloc(s) == llvm-mc")
    return len(k_text)


# =========================================================================
# Differential Assembly Corpora
# =========================================================================

A64_XZR_SP_ALIASES = """\
.text
.global a64_xzr_sp_aliases
a64_xzr_sp_aliases:
    // Wave 21/22 regression lock-in: mov xN, xzr / mov wN, wzr / mov sp, xN / mov xN, sp
    mov x1, xzr
    mov x0, xzr
    mov x29, xzr
    mov w1, wzr
    mov w15, wzr
    mov xzr, x2
    mov wzr, w3
    mov xzr, xzr
    mov wzr, wzr
    mov x1, sp
    mov sp, x1
    mov w1, wsp
    mov wsp, w1
    mov sp, sp
    mov sp, #1
    mov sp, #0xff
    mov x0, x1
    mov w2, w3
    mov x4, #0
    mov x5, #42
    mov x6, #-1
    mov w7, #123

    // Zero-reg & SP aliases: cmp / cmn / tst / neg / negs / mvn
    cmp x0, x1
    cmp x0, xzr
    cmp xzr, x1
    cmp x0, #0
    cmp x0, #4095
    cmp x0, #4096
    cmp sp, #16
    cmp sp, x2
    cmp w0, wzr
    cmp w1, #7
    cmn x0, x1
    cmn x0, #16
    cmn x0, #4096
    cmn sp, #32
    cmn sp, x3
    tst x0, x1
    tst x0, xzr
    tst x0, #0xff
    tst w0, #1
    neg x0, x1
    neg x0, xzr
    negs x2, x3
    neg w4, w5
    negs w6, w7
    mvn x0, x1
    mvn x0, xzr
    mvn w2, w3

    // add / sub / adds / subs (imm12, lsl #12, extended-reg SP, shifted-reg)
    add x0, x1, #0
    add x0, x1, #4095
    add x0, x1, #4096
    add sp, sp, #64
    add x0, sp, #16
    add sp, x1, #32
    add sp, sp, x2
    add x0, sp, x3
    sub sp, sp, #64
    sub x0, sp, #16
    sub x0, sp, x2
    adds x0, x1, #4096
    subs xzr, x1, #4096
    subs x0, sp, #16
    subs x0, x1, xzr
    adds x0, x1, x2

    // Logical immediate & register (including sp/xzr legality)
    and x0, x1, x2
    and x0, x1, xzr
    orr x0, xzr, x1
    eor x0, x1, x2
    ands xzr, x1, x2
    and x0, x1, #0xff
    orr sp, xzr, #0xff
    ands xzr, x0, #0xff
    ret
"""

A64_CORE_SYS_ATOMICS = """\
.text
.global a64_core_sys_atomics
a64_core_sys_atomics:
    movz x0, #0x1234
    movk x0, #0x5678, lsl #16
    movk x0, #0x9abc, lsl #32
    movn x1, #0x42, lsl #16
    lsl x2, x0, #5
    lsr x3, x0, #7
    asr x4, x0, #11
    lsl w5, w0, #3
    mul x6, x2, x3
    udiv x7, x6, x4
    sdiv x8, x6, x4

    // Frame, pairs, loads/stores, unprivileged ldtr/sttr, NEON zero
    stp x29, x30, [sp, #-32]!
    stp d8, d9, [sp, #16]
    ldr x9, [x0, #24]
    str x9, [x0, #32]
    ldrb w10, [x0, #1]
    strb w10, [x0, #2]
    ldrh w11, [x0, #4]
    strh w11, [x0, #6]
    ldtr x12, [x0]
    sttr x12, [x0, #8]
    movi v8.16b, #0
    ldp d8, d9, [sp, #16]
    ldp x29, x30, [sp], #32

    // Branches + numeric labels + PC-rel + external relocs
1:
    cbz x0, 2f
    cbnz x1, 2f
    tbz x2, #63, 2f
    tbnz x3, #7, 2f
    b.eq 2f
    b.ne 1b
    adr x4, 2f
    adrp x5, ext_global
    add x5, x5, :lo12:ext_global
    bl ext_helper
2:
    // System registers & barriers & exceptions
    mrs x0, tpidr_el0
    msr tpidr_el0, x0
    mrs x1, sctlr_el1
    msr daifset, #2
    msr daifclr, #2
    dsb sy
    dsb ish
    dmb ish
    isb
    svc #0
    svc #0x1234
    hvc #0
    smc #0
    brk #1
    wfi
    wfe
    sev
    yield
    nop

    // Atomics (Acquire/Release, LL/SC, LSE)
    ldar x0, [x5]
    stlr x0, [x5]
    ldar w1, [x5]
    stlr w1, [x5]
    ldaxr x2, [x5]
    stlxr w3, x2, [x5]
    ldaddal x0, x1, [x5]
    casal x0, x1, [x5]
    ret
"""

A64_KEEL_HAL_MACROS = """\
.set FRAME_SZ, 48
.macro SAVE_PAIR r1, r2, off
    stp \\r1, \\r2, [sp, #\\off]
.endm
.macro RESTORE_PAIR r1, r2, off
    ldp \\r1, \\r2, [sp, #\\off]
.endm

.text
.global keel_hal_ctx_helper
keel_hal_ctx_helper:
    sub sp, sp, #FRAME_SZ
    SAVE_PAIR x29, x30, 0
    SAVE_PAIR x19, x20, 16
    SAVE_PAIR d8, d9, 32
    .irp reg, x0, x1, x2
        mov \\reg, xzr
    .endr
    .rept 2
        nop
    .endr
    RESTORE_PAIR d8, d9, 32
    RESTORE_PAIR x19, x20, 16
    RESTORE_PAIR x29, x30, 0
    add sp, sp, #FRAME_SZ
    ret
"""

RV64_CORE_ATOMICS_MACROS = """\
.set RV_FRAME, 32
.macro RV_ZERO reg
    addi \\reg, x0, 0
.endm

.text
.global rv64_core_and_atomics
rv64_core_and_atomics:
    addi sp, sp, -RV_FRAME
    sd ra, 24(sp)
    sd s0, 16(sp)
    fsd fs0, 8(sp)

    // RV64I / M / shifts
    add t0, a0, a1
    sub t1, t0, a2
    addi t2, t1, -128
    addiw t3, t2, 64
    and t4, t0, t1
    or t5, t0, t1
    xor t6, t0, t1
    andi a3, t0, 255
    ori a4, t0, 15
    xori a5, t0, -1
    slt a6, a0, a1
    sltu a7, a0, a1
    sll t0, a0, a1
    srl t1, a0, a1
    sra t2, a0, a1
    slli t3, a0, 12
    srli t4, a0, 63
    srai t5, a0, 7
    slliw t6, a0, 31
    srliw a3, a0, 1
    sraiw a4, a0, 3
    lui s0, 0x12345
    mul t0, a0, a1
    div t1, a0, a1
    rem t2, a0, a1
    mulw t3, a0, a1
    divw t4, a0, a1

    // Branches + pseudos
    mv a2, a0
    not a3, a1
    neg a4, a2
    RV_ZERO t0
1:
    beq a0, a1, 2f
    bne a0, a1, 2f
    blt a0, a1, 2f
    bge a0, a1, 2f
    bltu a0, a1, 2f
    bgeu a0, a1, 2f
    beqz a0, 1b
    bnez a1, 2f
2:
    // Zicsr & privileged
    csrr t0, sstatus
    csrw sscratch, t0
    csrs sie, a0
    csrc sip, a1
    csrrwi t1, sscratch, 7
    csrrsi t2, sstatus, 2
    csrrci t3, sstatus, 2
    fence rw, rw
    sfence.vma
    wfi

    // RV64A atomics
    lr.d.aqrl t0, (a0)
    sc.d.aqrl t1, t0, (a0)
    amoadd.d.aqrl t2, a1, (a0)
    amoswap.d.aqrl t3, a1, (a0)
    amoand.d.aqrl t4, a1, (a0)
    amoor.d.aqrl t5, a1, (a0)

    .irp r, t0, t1
        addi \\r, \\r, 1
    .endr

    fld fs0, 8(sp)
    ld s0, 16(sp)
    ld ra, 24(sp)
    addi sp, sp, RV_FRAME
    ret
"""

X64_CORE_ATOMICS_SIMD = """\
.text
.global x64_core_and_simd
x64_core_and_simd:
    pushq %rbp
    movq %rsp, %rbp
    pushq %rbx
    pushq %r12
    subq $32, %rsp

    // GPR moves, SIB with r8..r15, RIP-rel external relocation
    movq %rdi, %rbx
    movq %rsi, %r12
    movl %edx, %r8d
    movabsq $0x1122334455667788, %r9
    leaq 16(%rdi,%rsi,8), %r10
    leaq -8(%r12,%r8,4), %r11
    leaq ext_x64_sym(%rip), %rcx
    movq (%rcx), %rax
    movq %rax, 8(%rsp)

    // ALU, shifts, cmov, unary, atomics
    addq %r12, %rbx
    subq %r10, %rbx
    andq %r11, %rbx
    orq %r9, %rbx
    xorq %rbx, %r12
    addq $0x123456, %rbx
    imulq %r12, %rbx
    shlq $5, %rbx
    shrq $3, %rbx
    sarq $2, %rbx
    rolq $7, %rbx
    rorq $1, %rbx
    negq %rbx
    notq %r12
    cmpq %r12, %rbx
    cmoveq %r12, %rbx
    cmovneq %r10, %rbx
    xchgq %rbx, (%rcx)
    lock xaddq %r12, (%rcx)
    lock cmpxchgq %r10, (%rcx)

    // SSE2 + AVX2
    movsd (%rcx), %xmm0
    movsd 8(%rcx), %xmm1
    addsd %xmm1, %xmm0
    subsd %xmm1, %xmm0
    mulsd %xmm1, %xmm0
    divsd %xmm1, %xmm0
    pxor %xmm2, %xmm2
    paddd %xmm1, %xmm0
    paddq %xmm1, %xmm0
    ucomisd %xmm1, %xmm0
    xorpd %xmm1, %xmm0
    movdqu %xmm0, (%rsp)
    movdqu (%rsp), %xmm3
    vpaddd %ymm9, %ymm8, %ymm10
    vaddpd %ymm10, %ymm8, %ymm11
    vmulpd %ymm11, %ymm9, %ymm12
    vzeroupper

    call ext_x64_fn
    addq $32, %rsp
    popq %r12
    popq %rbx
    popq %rbp
    ret
"""


# =========================================================================
# Fail-Closed Negative Controls (BOTH kova as AND llvm-mc MUST REJECT)
# =========================================================================

NEGATIVE_CASES: List[Tuple[str, str, str, str, str]] = [
    # (name, kova_target, mc_triple, mc_mattr, bad_asm)
    ("a64_mov_sp_xzr", "aarch64-linux", "aarch64-none-elf", "", ".text\nmov sp, xzr\n"),
    ("a64_mov_xzr_sp", "aarch64-linux", "aarch64-none-elf", "", ".text\nmov xzr, sp\n"),
    ("a64_add_rn_xzr_imm", "aarch64-linux", "aarch64-none-elf", "", ".text\nadd x0, xzr, #1\n"),
    ("a64_add_rd_xzr_imm", "aarch64-linux", "aarch64-none-elf", "", ".text\nadd xzr, x0, #1\n"),
    ("a64_adds_rd_sp_imm", "aarch64-linux", "aarch64-none-elf", "", ".text\nadds sp, x0, #1\n"),
    ("a64_adds_imm_4097", "aarch64-linux", "aarch64-none-elf", "", ".text\nadds x0, x1, #4097\n"),
    ("a64_cmp_xzr_imm", "aarch64-linux", "aarch64-none-elf", "", ".text\ncmp xzr, #0\n"),
    ("a64_cmp_x0_sp", "aarch64-linux", "aarch64-none-elf", "", ".text\ncmp x0, sp\n"),
    ("a64_tst_sp_imm", "aarch64-linux", "aarch64-none-elf", "", ".text\ntst sp, #0xff\n"),
    ("a64_neg_sp", "aarch64-linux", "aarch64-none-elf", "", ".text\nneg x0, sp\n"),
    ("a64_mvn_sp", "aarch64-linux", "aarch64-none-elf", "", ".text\nmvn x0, sp\n"),
    ("a64_and_rn_sp_imm", "aarch64-linux", "aarch64-none-elf", "", ".text\nand x0, sp, #0xff\n"),
    ("a64_ldr_rt_sp", "aarch64-linux", "aarch64-none-elf", "", ".text\nldr sp, [x0]\n"),
    ("a64_ldr_rn_xzr", "aarch64-linux", "aarch64-none-elf", "", ".text\nldr x0, [xzr]\n"),
    ("a64_svc_65536", "aarch64-linux", "aarch64-none-elf", "", ".text\nsvc #65536\n"),
    ("a64_lsl_shift_64", "aarch64-linux", "aarch64-none-elf", "", ".text\nlsl x0, x1, #64\n"),
    ("a64_movz_imm16_ovf", "aarch64-linux", "aarch64-none-elf", "", ".text\nmovz x0, #65536\n"),
    ("rv64_addi_2048", "riscv64", "riscv64-none-elf", "", ".text\naddi a0, a1, 2048\n"),
    ("rv64_addi_neg2049", "riscv64", "riscv64-none-elf", "", ".text\naddi a0, a1, -2049\n"),
    ("rv64_lui_uimm20_ovf", "riscv64", "riscv64-none-elf", "", ".text\nlui a0, 0x100000\n"),
    ("rv64_slli_64", "riscv64", "riscv64-none-elf", "", ".text\nslli a0, a1, 64\n"),
    ("rv64_slliw_32", "riscv64", "riscv64-none-elf", "", ".text\nslliw a0, a1, 32\n"),
    ("rv64_csrrwi_32", "riscv64", "riscv64-none-elf", "", ".text\ncsrrwi a0, sstatus, 32\n"),
    ("x64_sib_rsp_index", "x86_64-linux", "x86_64-unknown-linux-gnu", "", ".text\nleaq (%rax,%rsp,4), %rcx\n"),
    ("x64_addq_imm32_ovf", "x86_64-linux", "x86_64-unknown-linux-gnu", "", ".text\naddq $0x80000000, %rbx\n"),
]


# =========================================================================
# `--verify-abi` Positive & Negative Controls (AAPCS64, RV64, Win64)
# =========================================================================

ABI_TESTS: List[Tuple[str, str, str, bool, str]] = [
    # (name, target, abi, expect_ok, asm_src)
    (
        "abi_aapcs64_valid_d8_x19_saved",
        "aarch64-linux",
        "aapcs64",
        True,
        """.text
.global good_a64
good_a64:
    stp x29, x30, [sp, #-48]!
    stp x19, x20, [sp, #16]
    stp d8, d9, [sp, #32]
    mov x19, xzr
    movi v8.16b, #0
    bl ext_fn
    ldp d8, d9, [sp, #32]
    ldp x19, x20, [sp, #16]
    ldp x29, x30, [sp], #48
    ret
""",
    ),
    (
        "abi_aapcs64_neg_clobber_d8",
        "aarch64-linux",
        "aapcs64",
        False,
        """.text
.global bad_a64_d8
bad_a64_d8:
    movi v8.16b, #0
    ret
""",
    ),
    (
        "abi_aapcs64_neg_clobber_x19",
        "aarch64-linux",
        "aapcs64",
        False,
        """.text
.global bad_a64_x19
bad_a64_x19:
    mov x19, xzr
    ret
""",
    ),
    (
        "abi_aapcs64_neg_sp_unbalanced",
        "aarch64-linux",
        "aapcs64",
        False,
        """.text
.global bad_a64_sp
bad_a64_sp:
    sub sp, sp, #16
    ret
""",
    ),
    (
        "abi_aapcs64_neg_misaligned_call",
        "aarch64-linux",
        "aapcs64",
        False,
        """.text
.global bad_a64_align
bad_a64_align:
    sub sp, sp, #8
    bl ext_fn
    add sp, sp, #8
    ret
""",
    ),
    (
        "abi_rv64_valid_s0_fs0_saved",
        "riscv64",
        "rv64",
        True,
        """.text
.global good_rv64
good_rv64:
    addi sp, sp, -32
    sd ra, 24(sp)
    sd s0, 16(sp)
    fsd fs0, 8(sp)
    addi s0, a0, 1
    fld fs0, 0(a1)
    fld fs0, 8(sp)
    ld s0, 16(sp)
    ld ra, 24(sp)
    addi sp, sp, 32
    ret
""",
    ),
    (
        "abi_rv64_neg_clobber_s2",
        "riscv64",
        "rv64",
        False,
        """.text
.global bad_rv64_s2
bad_rv64_s2:
    addi s2, a0, 7
    ret
""",
    ),
    (
        "abi_rv64_neg_clobber_fs1",
        "riscv64",
        "rv64",
        False,
        """.text
.global bad_rv64_fs1
bad_rv64_fs1:
    fld fs1, 0(a0)
    ret
""",
    ),
    (
        "abi_rv64_neg_sp_unbalanced",
        "riscv64",
        "rv64",
        False,
        """.text
.global bad_rv64_sp
bad_rv64_sp:
    addi sp, sp, -16
    ret
""",
    ),
    (
        "abi_win64_valid_xmm6_rbx_saved",
        "x86_64-windows",
        "win64",
        True,
        """.text
.global good_win64
good_win64:
    pushq %rbx
    subq $32, %rsp
    movdqu %xmm6, 16(%rsp)
    movq %rcx, %rbx
    pxor %xmm6, %xmm6
    movdqu 16(%rsp), %xmm6
    addq $32, %rsp
    popq %rbx
    ret
""",
    ),
    (
        "abi_win64_neg_clobber_xmm6",
        "x86_64-windows",
        "win64",
        False,
        """.text
.global bad_win64_xmm6
bad_win64_xmm6:
    pxor %xmm6, %xmm6
    ret
""",
    ),
    (
        "abi_win64_neg_clobber_rbx",
        "x86_64-windows",
        "win64",
        False,
        """.text
.global bad_win64_rbx
bad_win64_rbx:
    movq %rcx, %rbx
    ret
""",
    ),
    (
        "abi_win64_neg_sp_unbalanced",
        "x86_64-windows",
        "win64",
        False,
        """.text
.global bad_win64_sp
bad_win64_sp:
    subq $32, %rsp
    ret
""",
    ),
]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--kova", default="kova", help="Path to kova binary")
    ap.add_argument(
        "--allow-missing-llvm-mc",
        action="store_true",
        help="Skip llvm-mc comparison if llvm-mc is not installed (still runs kova negative & ABI tests)",
    )
    args = ap.parse_args()

    llvm_mc = find_llvm_mc()
    if llvm_mc is None and not args.allow_missing_llvm_mc:
        raise RuntimeError(
            "Required `llvm-mc` binary not found on PATH (pass --allow-missing-llvm-mc only on runners without LLVM)"
        )

    total_bytes = 0
    a64_mattr = "+lse"
    if llvm_mc is not None:
        probe = subprocess.run(
            [llvm_mc, "-triple=aarch64-none-elf", "-mattr=+lse,+el3", "-show-encoding"],
            input="smc #0\n",
            capture_output=True,
            text=True,
        )
        if probe.returncode == 0:
            a64_mattr = "+lse,+el3"
    with tempfile.TemporaryDirectory(prefix="kova_mod_asm_diff_") as tmp:
        # 1. Byte-exact differential corpora vs llvm-mc
        corpora = [
            ("a64_xzr_sp_aliases", "aarch64-linux", "aarch64-none-elf", a64_mattr, A64_XZR_SP_ALIASES, True),
            ("a64_core_sys_atomics", "aarch64-linux", "aarch64-none-elf", a64_mattr, A64_CORE_SYS_ATOMICS, True),
            ("a64_keel_hal_macros", "aarch64-linux", "aarch64-none-elf", a64_mattr, A64_KEEL_HAL_MACROS, True),
            ("rv64_core_atomics_macros", "riscv64", "riscv64-none-elf", "+m,+a,+d", RV64_CORE_ATOMICS_MACROS, True),
            ("x64_core_atomics_simd", "x86_64-linux", "x86_64-unknown-linux-gnu", "+avx2", X64_CORE_ATOMICS_SIMD, True),
        ]
        if llvm_mc is not None:
            for name, ktgt, triple, mattr, src, chk_rel in corpora:
                total_bytes += diff_one_corpus(args.kova, llvm_mc, tmp, name, ktgt, triple, mattr, src, chk_rel)
        else:
            print("  [SKIP] llvm-mc not installed; assembling corpora with kova only")
            for name, ktgt, _triple, _mattr, src, _chk_rel in corpora:
                s_p = os.path.join(tmp, f"{name}.S")
                o_p = os.path.join(tmp, f"{name}.o")
                open(s_p, "w", encoding="utf-8").write(src)
                run_checked([args.kova, "as", s_p, ktgt, o_p])

        # 2. Fail-closed negative controls (kova as AND llvm-mc MUST BOTH reject!)
        for name, ktgt, triple, mattr, bad_src in NEGATIVE_CASES:
            s_p = os.path.join(tmp, f"neg_{name}.S")
            o_p = os.path.join(tmp, f"neg_{name}.o")
            open(s_p, "w", encoding="utf-8").write(bad_src)
            pk = subprocess.run([args.kova, "as", s_p, ktgt, o_p], capture_output=True, text=True)
            if pk.returncode == 0:
                raise AssertionError(f"[NEG FAIL] kova as ACCEPTED invalid `{name}`:\n{bad_src}")
            if llvm_mc is not None:
                mc_cmd = [llvm_mc, f"-triple={triple}", "-filetype=obj", s_p, "-o", o_p + ".mc"]
                if mattr:
                    mc_cmd.insert(2, f"-mattr={mattr}")
                pm = subprocess.run(mc_cmd, capture_output=True, text=True)
                if pm.returncode == 0:
                    raise AssertionError(f"[NEG SANITY FAIL] llvm-mc accepted negative case `{name}`:\n{bad_src}")
        print(f"  [NEG-PASS] {len(NEGATIVE_CASES)}/{len(NEGATIVE_CASES)} invalid reg/imm cases rejected fail-closed")

        # 3. `kova as --verify-abi` positive & negative controls
        for name, ktgt, abi, expect_ok, src in ABI_TESTS:
            s_p = os.path.join(tmp, f"{name}.S")
            o_p = os.path.join(tmp, f"{name}.o")
            open(s_p, "w", encoding="utf-8").write(src)
            p = subprocess.run([args.kova, "as", "--verify-abi", abi, s_p, ktgt, o_p], capture_output=True, text=True)
            if expect_ok and p.returncode != 0:
                raise AssertionError(
                    f"[ABI-POS FAIL] `{name}` expected PASS, got rc={p.returncode}\nSTDOUT:{p.stdout}\nSTDERR:{p.stderr}"
                )
            if not expect_ok and p.returncode == 0:
                raise AssertionError(
                    f"[ABI-NEG FAIL] `{name}` expected REJECT, but kova as --verify-abi {abi} ACCEPTED!"
                )
        print(f"  [ABI-PASS] {len(ABI_TESTS)}/{len(ABI_TESTS)} `--verify-abi` positive & negative controls passed")

        # 4. Bonus live regression check against real `keel/arch/aarch64/hal.S` if present in sibling workspace
        keel_a64 = "/Users/lijie/source/taut-lang/keel/arch/aarch64/hal.S"
        if os.path.isfile(keel_a64):
            keel_o = os.path.join(tmp, "keel_a64_hal.o")
            run_checked([args.kova, "as", keel_a64, "aarch64-linux", keel_o])
            print("  [KEEL-PASS] Assembled real keel/arch/aarch64/hal.S (mov x1, xzr regression permanently fixed!)")

    print(
        f"MOD_ASM LLVM-MC DIFFERENTIAL & ABI GATE PASS: {len(corpora)} corpora ({total_bytes}B byte-exact), "
        f"{len(NEGATIVE_CASES)} negative controls, {len(ABI_TESTS)} ABI checks!"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
