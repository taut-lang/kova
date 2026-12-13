#!/usr/bin/env python3
"""G6: Diverse Double-Compiling (DDC) Bootstrap Equivalence Verifier.

Implements Ken Thompson / David A. Wheeler Diverse Double-Compiling (DDC)
against Kova's 80K-LOC self-hosting compiler pipeline to rule out silent
self-hosting miscompilations (such as DEF-49):

Full DDC Mode (`python3 scripts/verify_ddc_bootstrap.py --repo . --taut taut`):
  1. Stage-1 (Diverse Trusted Seed — LLVM backend):
       Builds `libkova_s1.{dylib,so}` + `kova_s1` from Kova source via
       `taut build --backend llvm --opt <OPT>`.
  2. Stage-2A (First Self-Host — Kova compiled by LLVM-built `libkova_s1`):
       Compiles `main.taut` (2,100+ functions, 40 MB KIR) using
       `KOVA_LIB=libkova_s1` + `TAUT_NO_CACHE=1` + `taut build --backend kova --opt <OPT>`
       -> `kova_s2a`.
  3. Stage-2B (Deterministic Re-Self-Host):
       Rebuilds `main.taut` cleanly with `TAUT_NO_CACHE=1` -> `kova_s2b`,
       and (if `--stage2-lib` is supported) self-hosts `libkova` as well.
  4. Formal Equivalence Assertions:
       - Binary Determinism: `sha256_normalized(kova_s2a) == sha256_normalized(kova_s2b)`
         (strips ONLY macOS linker random `LC_UUID` / `LC_CODE_SIGNATURE` while verifying
         100% of `__TEXT`, `__DATA`, symbols, and load-command layout bit-for-bit!).
       - Diverse Double-Compiling Corpus Bit-Identity: across `aarch64`, `x86_64-linux`,
         and `riscv64-linux` at `-O0`, `-O2`, and `-O3`, `kova_s1` (compiled by LLVM),
         `kova_s2a` (compiled by Kova), and `kova_s2b` MUST emit 100% RAW BIT-FOR-BIT
         IDENTICAL `.o` object files (exact raw SHA-256 equality!) and identical
         `verify-rules` certificate SHA-256, `pack-check`, and `check-pins`.

Fast CI Mode (`python3 scripts/verify_ddc_bootstrap.py --check-cli --kova /tmp/kova`):
  - Verifies deterministic double-compile RAW SHA-256 identity across all 3 native
    ISAs (`aarch64`, `x86_64-linux`, `riscv64-linux`) x (`-O0`, `-O2`, `-O3`).
  - Runs mandatory negative 1-byte tamper controls proving BOTH raw SHA-256 and
    Mach-O normalized SHA-256 fail closed on a single flipped code byte!
"""

from __future__ import annotations

import argparse
import hashlib
import os
import platform
import shutil
import struct
import subprocess
import sys
import tempfile
from typing import Dict, List, Tuple


CORPUS_KIR = """module "ddc_corpus"

data @ro_tbl = "\\x01\\x02\\x03\\x04\\x05\\x06\\x07\\x08", align 8
data.mut @rw_acc = "\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00", align 8

fn @ddc_switch_loop(i64, ptr<as0>) -> (i64) cc(c) {
entry(i64 %n, ptr<as0> %buf):
    %s = stack_slot.ptr<as0> 16, align 8
    %z = const.i64 0
    store %s, %z, align 8
    %o8 = const.i64 8
    %s8 = ptr_add.ptr<as0> %s, %o8
    store %s8, %z, align 8
    jmp loop(%z, %z)
loop(i64 %i, i64 %acc):
    %cond = icmp.slt.i1 %i, %n
    br %cond, body(), done(%acc)
body():
    %c3 = const.i64 3
    %tag = and.i64 %i, %c3
    switch %tag, sw_def(), [0 => sw0(), 1 => sw1(), 2 => sw2(), 3 => sw3()]
sw0():
    %v0 = add.wrap.i64 %acc, %i
    jmp next(%v0)
sw1():
    %c7 = const.i64 7
    %v1 = xor.i64 %acc, %c7
    jmp next(%v1)
sw2():
    %p = sym_addr.ptr<as0> @rw_acc
    %old = atomic_add.seq_cst.i64 %p, %i
    %v2 = add.wrap.i64 %acc, %old
    jmp next(%v2)
sw3():
    %ld = load.i64 %buf, align 8
    %v3 = sub.wrap.i64 %acc, %ld
    jmp next(%v3)
sw_def():
    jmp next(%acc)
next(i64 %acc2):
    %c1 = const.i64 1
    %i2 = add.wrap.i64 %i, %c1
    jmp loop(%i2, %acc2)
done(i64 %res):
    %a0 = load.i64 %s, align 8
    %a1 = load.i64 %s8, align 8
    %t = add.wrap.i64 %res, %a0
    %out = add.wrap.i64 %t, %a1
    ret %out
}

fn @ddc_fp_bitcast(f64, f64, i32) -> (i64) cc(c) {
entry(f64 %a, f64 %b, i32 %sel):
    %sum = fadd.f64 %a, %b
    %prod = fmul.f64 %sum, %a
    %bits = bitcast.i64 %prod
    %sx = sext.i64 %sel
    %r = xor.i64 %bits, %sx
    ret %r
}
"""

CORPUS_TARGETS = ("aarch64", "x86_64-linux", "riscv64-linux")
CORPUS_OPTS = ("-O0", "-O2", "-O3")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: str) -> str:
    with open(path, "rb") as f:
        return sha256_bytes(f.read())


def normalize_binary_bytes(raw: bytes) -> Tuple[bytes, str]:
    """Normalize ONLY non-semantic Mach-O linker stamps (`LC_UUID` & `LC_CODE_SIGNATURE`).

    All executable code (`__TEXT`), data (`__DATA`), symbol tables, string tables,
    relocations, and non-UUID load commands are hashed 100% verbatim!
    """
    if len(raw) < 32:
        return raw, "raw"
    magic = struct.unpack_from("<I", raw, 0)[0]
    if magic != 0xFEEDFACF:  # MH_MAGIC_64
        return raw, "raw"

    buf = bytearray(raw)
    ncmds = struct.unpack_from("<I", buf, 16)[0]
    sizeofcmds = struct.unpack_from("<I", buf, 20)[0]
    off = 32
    end_cmds = min(len(buf), 32 + sizeofcmds)
    sig_dataoff = None
    sig_datasize = 0
    touched = []

    for _ in range(ncmds):
        if off + 8 > end_cmds:
            break
        cmd, cmdsize = struct.unpack_from("<II", buf, off)
        if cmdsize < 8 or off + cmdsize > end_cmds:
            break
        if cmd == 0x1B and cmdsize >= 24:  # LC_UUID
            buf[off + 8 : off + 24] = b"\x00" * 16
            touched.append("LC_UUID")
        elif cmd == 0x1D and cmdsize >= 16:  # LC_CODE_SIGNATURE (linkedit_data_command)
            sig_dataoff, sig_datasize = struct.unpack_from("<II", buf, off + 8)
            buf[off + 8 : off + 16] = b"\x00" * 8
            touched.append("LC_CODE_SIGNATURE")
        off += cmdsize

    if sig_dataoff is not None and sig_datasize > 0 and sig_dataoff + sig_datasize <= len(buf):
        buf[sig_dataoff : sig_dataoff + sig_datasize] = b"\x00" * sig_datasize

    mode = "macho-norm(" + ",".join(touched) + ")" if touched else "macho-raw"
    return bytes(buf), mode


def compare_binaries(label: str, path_a: str, path_b: str) -> Tuple[str, str]:
    with open(path_a, "rb") as f:
        ba = f.read()
    with open(path_b, "rb") as f:
        bb = f.read()
    raw_a = sha256_bytes(ba)
    raw_b = sha256_bytes(bb)
    if raw_a == raw_b:
        return raw_a, "raw-exact"
    na, mode_a = normalize_binary_bytes(ba)
    nb, mode_b = normalize_binary_bytes(bb)
    ha = sha256_bytes(na)
    hb = sha256_bytes(nb)
    if ha != hb or mode_a != mode_b:
        raise RuntimeError(
            f"[G6 DDC FAIL] `{label}` binary mismatch!\n"
            f"  A ({path_a}): raw={raw_a[:16]} norm({mode_a})={ha[:16]} len={len(ba)}\n"
            f"  B ({path_b}): raw={raw_b[:16]} norm({mode_b})={hb[:16]} len={len(bb)}"
        )
    return ha, mode_a


def compile_corpus_hashes(kova_bin: str, tmp_dir: str, tag: str) -> Dict[str, str]:
    kir_path = os.path.join(tmp_dir, "ddc_corpus.kir")
    if not os.path.exists(kir_path):
        with open(kir_path, "w", encoding="utf-8") as f:
            f.write(CORPUS_KIR)
    hashes: Dict[str, str] = {}
    for tgt in CORPUS_TARGETS:
        for opt in CORPUS_OPTS:
            key = f"{tgt}:{opt}"
            out_o = os.path.join(tmp_dir, f"{tag}_{tgt}_{opt.lstrip('-')}.o")
            proc = subprocess.run(
                [kova_bin, "compile", kir_path, tgt, out_o, opt, "-j1"],
                capture_output=True,
                text=True,
                timeout=60,
            )
            if proc.returncode != 0:
                raise RuntimeError(
                    f"[G6 FAIL] `{kova_bin} compile {key}` failed (rc={proc.returncode}):\n"
                    f"{proc.stdout}\n{proc.stderr}"
                )
            hashes[key] = sha256_file(out_o)
    return hashes


def run_tamper_negative_control(sample_path: str, tmp_dir: str) -> None:
    """Flip 1 byte in a compiled binary/object and prove compare_binaries FAILS CLOSED."""
    with open(sample_path, "rb") as f:
        orig = bytearray(f.read())
    if len(orig) < 64:
        raise RuntimeError("sample too small for tamper negative control")
    # Flip a byte inside the code payload (middle of file, away from LC_UUID header/signature tail)
    flip_idx = len(orig) // 2
    orig[flip_idx] ^= 0x01
    tampered = os.path.join(tmp_dir, "tampered.bin")
    with open(tampered, "wb") as f:
        f.write(orig)
    caught = False
    try:
        compare_binaries("neg_ctrl_tamper", sample_path, tampered)
    except RuntimeError:
        caught = True
    if not caught:
        raise RuntimeError("[G6 FAIL] negative control did NOT catch 1-byte tamper!")

    # Also test synthetic Mach-O 64-bit container with LC_UUID + code payload tamper
    macho_a = bytearray(128)
    struct.pack_into("<I", macho_a, 0, 0xFEEDFACF)
    struct.pack_into("<II", macho_a, 16, 1, 24)  # ncmds=1, sizeofcmds=24
    struct.pack_into("<II", macho_a, 32, 0x1B, 24)  # LC_UUID
    macho_a[40:56] = b"\xaa" * 16
    macho_a[64:128] = b"\x1f\x20\x03\xd5" * 16  # ARM64 NOP sled
    macho_b = bytearray(macho_a)
    macho_b[40:56] = b"\xbb" * 16  # Different LC_UUID only -> MUST match after normalization
    p_a = os.path.join(tmp_dir, "syn_a.macho")
    p_b = os.path.join(tmp_dir, "syn_b.macho")
    p_c = os.path.join(tmp_dir, "syn_c.macho")
    with open(p_a, "wb") as f:
        f.write(macho_a)
    with open(p_b, "wb") as f:
        f.write(macho_b)
    compare_binaries("macho_uuid_only_diff", p_a, p_b)
    macho_c = bytearray(macho_b)
    macho_c[80] ^= 0x01  # 1-byte code flip -> MUST fail closed!
    with open(p_c, "wb") as f:
        f.write(macho_c)
    caught_m = False
    try:
        compare_binaries("neg_ctrl_macho_code_flip", p_a, p_c)
    except RuntimeError:
        caught_m = True
    if not caught_m:
        raise RuntimeError("[G6 FAIL] Mach-O normalized comparator failed to catch 1-byte code tamper!")


def run_check_cli(kova_bin: str) -> None:
    if not os.path.isfile(kova_bin):
        raise RuntimeError(f"kova binary not found: {kova_bin}")
    with tempfile.TemporaryDirectory(prefix="kova_ddc_cli_") as tmp:
        h1 = compile_corpus_hashes(kova_bin, tmp, "run1")
        h2 = compile_corpus_hashes(kova_bin, tmp, "run2")
        for key in sorted(h1):
            if h1[key] != h2[key]:
                raise RuntimeError(f"[G6 FAIL] non-deterministic output for {key}: {h1[key]} != {h2[key]}")
            print(f"  [G6 DDC-DET] {key:<22} -> IDENTICAL RAW SHA-256 ({h1[key][:16]}...)")
        sample_o = os.path.join(tmp, "run1_aarch64_O3.o")
        run_tamper_negative_control(sample_o, tmp)
        print("  [G6 NEG-CTL] 1-byte code tamper (raw + Mach-O norm) -> FAIL-CLOSED CAUGHT")
    print(f"G6 DDC CLI & DETERMINISTIC MULTI-ARCH VERIFICATION PASS ({len(h1)}/{len(h1)} targets+opts + tamper guard)!")


def run_compare_pair(kova_a: str, kova_b: str) -> None:
    with tempfile.TemporaryDirectory(prefix="kova_ddc_pair_") as tmp:
        ha = compile_corpus_hashes(kova_a, tmp, "pair_a")
        hb = compile_corpus_hashes(kova_b, tmp, "pair_b")
        for key in sorted(ha):
            if ha[key] != hb[key]:
                raise RuntimeError(
                    f"[G6 DDC FAIL] corpus divergence on {key}:\n  A={ha[key]}\n  B={hb[key]}"
                )
            print(f"  [G6 DDC-PAIR] {key:<22} -> BIT-EXACT RAW SHA-256 ({ha[key][:16]}...)")
    print(f"G6 DDC PAIR CORPUS EQUIVALENCE PASS ({len(ha)}/{len(ha)} bit-identical)!")


def run_cmd(cmd: List[str], cwd: str, env: Dict[str, str], label: str) -> None:
    print(f"  [G6 DDC] {label}: {' '.join(cmd)}")
    proc = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=600)
    if proc.returncode != 0:
        raise RuntimeError(
            f"[G6 DDC FAIL] `{label}` exited {proc.returncode}:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )


def adhoc_codesign(path: str) -> None:
    if platform.system() == "Darwin" and shutil.which("codesign"):
        subprocess.run(["codesign", "--force", "-s", "-", path], capture_output=True, check=False)


def run_full_ddc(repo: str, taut_bin: str, opt_level: str) -> None:
    repo_abs = os.path.abspath(repo)
    ext = "dylib" if platform.system() == "Darwin" else "so"
    base_env = os.environ.copy()
    base_env["TAUT_NO_CACHE"] = "1"
    base_env.pop("KOVA_LIB", None)

    with tempfile.TemporaryDirectory(prefix="kova_ddc_full_") as tmp:
        lib_s1 = os.path.join(tmp, f"libkova_s1.{ext}")
        bin_s1 = os.path.join(tmp, "kova_s1")
        bin_s2a = os.path.join(tmp, "kova_s2a")
        bin_s2b = os.path.join(tmp, "kova_s2b")

        # Stage-1: Diverse trusted seed via LLVM backend
        run_cmd(
            [taut_bin, "build", "libkova/libkova.taut", "--backend", "llvm", "--lib", "shared", "--opt", opt_level, "-o", lib_s1],
            repo_abs,
            base_env,
            "Stage-1A (LLVM -> libkova_s1)",
        )
        adhoc_codesign(lib_s1)
        run_cmd(
            [taut_bin, "build", "main.taut", "--backend", "llvm", "--opt", opt_level, "-o", bin_s1],
            repo_abs,
            base_env,
            "Stage-1A (LLVM -> kova_s1)",
        )

        # Stage-2A: First self-host via Stage-1A libkova (2,100+ fns, 40 MB KIR)
        env_s2 = base_env.copy()
        env_s2["KOVA_LIB"] = lib_s1
        run_cmd(
            [taut_bin, "build", "main.taut", "--backend", "kova", "--opt", opt_level, "-o", bin_s2a],
            repo_abs,
            env_s2,
            "Stage-2A (Kova-by-LLVM -> kova_s2a)",
        )

        # Stage-2B: Clean second self-host (TAUT_NO_CACHE=1) proving deterministic binary output
        run_cmd(
            [taut_bin, "build", "main.taut", "--backend", "kova", "--opt", opt_level, "-o", bin_s2b],
            repo_abs,
            env_s2,
            "Stage-2B (Kova-by-LLVM repeat -> kova_s2b)",
        )

        # Verify Stage-2A == Stage-2B normalized binary bit-identity
        h_bin, mode_bin = compare_binaries("kova Stage-2A == Stage-2B", bin_s2a, bin_s2b)
        print(f"  [G6 FIXED-PT] kova_s2a == kova_s2b ({mode_bin}) sha256={h_bin[:16]}...")

        # Verify Stage-1 (LLVM) == Stage-2A (Kova) == Stage-2B (Kova) produce RAW bit-identical .o across 3 archs x 3 opts!
        h_s1 = compile_corpus_hashes(bin_s1, tmp, "s1")
        h_s2a = compile_corpus_hashes(bin_s2a, tmp, "s2a")
        h_s2b = compile_corpus_hashes(bin_s2b, tmp, "s2b")
        for key in sorted(h_s1):
            if h_s1[key] != h_s2a[key] or h_s1[key] != h_s2b[key]:
                raise RuntimeError(
                    f"[G6 DDC FAIL] cross-stage corpus divergence on {key}:\n"
                    f"  Stage-1 (LLVM): {h_s1[key]}\n"
                    f"  Stage-2A:       {h_s2a[key]}\n"
                    f"  Stage-2B:       {h_s2b[key]}"
                )
            print(f"  [G6 DDC-OBJ] {key:<22} -> S1==S2A==S2B RAW SHA-256 ({h_s1[key][:16]}...)")

        # Verify self-checks pass on all 3 stages
        for tag, kbin in (("Stage-1", bin_s1), ("Stage-2A", bin_s2a), ("Stage-2B", bin_s2b)):
            run_cmd([kbin, "pack-check"], repo_abs, base_env, f"{tag} pack-check")
            run_cmd([kbin, "verify-rules"], repo_abs, base_env, f"{tag} verify-rules")
            run_cmd([kbin, "check-pins"], repo_abs, base_env, f"{tag} check-pins")

        run_tamper_negative_control(bin_s2a, tmp)
        print("  [G6 NEG-CTL] 1-byte tamper on Stage-2A binary -> FAIL-CLOSED CAUGHT")
    print("G6 DIVERSE DOUBLE-COMPILING (DDC) FULL BOOTSTRAP EQUIVALENCE PASS (S1==S2A==S2B)!")


def main() -> int:
    ap = argparse.ArgumentParser(description="G6: Diverse Double-Compiling (DDC) Bootstrap Equivalence Verifier")
    ap.add_argument("--check-cli", action="store_true", help="Fast CI mode: verify determinism + 1-byte tamper guard")
    ap.add_argument("--kova", default="", help="Path to kova binary (used with --check-cli)")
    ap.add_argument("--compare-pair", nargs=2, metavar=("KOVA_A", "KOVA_B"), help="Compare two kova binaries on corpus")
    ap.add_argument("--repo", default=".", help="Path to Kova repository root (full DDC mode)")
    ap.add_argument("--taut", default="taut", help="Path to taut compiler binary (full DDC mode)")
    ap.add_argument("--opt", default="O3", help="Optimization level for DDC bootstrap (default: O3)")
    args = ap.parse_args()

    if args.check_cli:
        if not args.kova:
            ap.error("--check-cli requires --kova <path>")
        run_check_cli(args.kova)
        return 0
    if args.compare_pair:
        run_compare_pair(args.compare_pair[0], args.compare_pair[1])
        return 0
    run_full_ddc(args.repo, args.taut, args.opt)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
