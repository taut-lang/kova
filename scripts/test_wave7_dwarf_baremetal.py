#!/usr/bin/env python3
"""scripts/test_wave7_dwarf_baremetal.py — Live LLVM Tool Verification for Wave 7D:

1. DWARF v5 Typed Params & Locals (`llvm-dwarfdump --verify` + `--debug-info`):
   - Compiles KIR with `dbg.var` typed parameters (`i64`, `f64`, `i32`, `ptr`) & stack-slot local (`i64`)
     with `-g` for Mach-O ARM64, ELF64 AArch64, and ELF64 x86_64.
   - Asserts `llvm-dwarfdump --verify` exits 0 (0 DWARF errors!) on all 3 targets.
   - Asserts `llvm-dwarfdump --debug-info` prints exact `DW_TAG_formal_parameter` / `DW_TAG_variable`
     names, `DW_AT_type` (`i64`, `f64`, `i32`, `ptr`), and `DW_AT_location` (`DW_OP_reg*` / `DW_OP_regx` / `DW_OP_fbreg`).
2. Bare-Metal Primitives (`llvm-readobj --sections --symbols` + `llvm-objdump -d`):
   - Compiles `fn.naked.used section ".text.boot" @boot_entry`, `data.used section ".rodata.vec" @vectors`,
     `intrin.asm_barrier`, `intrin.asm_nop`, `intrin.asm_word` to Mach-O ARM64, ELF64 AArch64, and ELF64 x86_64.
   - Asserts custom sections (`.text.boot`, `.rodata.vec`, `__text_boot`, `__rodata_vec`),
     `SHF_GNU_RETAIN` (ELF64) / `NoDeadStrip` (Mach-O), zero-prologue `naked` disassembly,
     and exact emitted `nop` / `yield` / `ret` machine code!
3. LLDB Pretty-Printer (`tools/lldb_taut.py --self-test`).
"""

from __future__ import annotations

import argparse
import os
import shutil
import struct
import subprocess
import sys
import tempfile

DWARF_KIR = """module "wave7_live_dwarf"

fn @typed_kernel(i64, f64, i32, ptr<as0>) -> (i64) cc(c) {
entry(i64 %count, f64 %scale, i32 %flags, ptr<as0> %buf):
    dbg.var "count" i64 %count param line 4
    dbg.var "scale" f64 %scale param line 4
    dbg.var "flags" i32 %flags param line 4
    dbg.var "buf" ptr<as0> %buf param line 4
    %acc_slot = stack_slot.ptr<as0> 8, align 8
    dbg.var "acc_local" i64 %acc_slot local line 9
    %c1 = const.i64 1
    %sum = add.i64 %count, %c1
    dbg.var "sum_reg" i64 %sum local line 11
    store %acc_slot, %sum, align 8
    %f1 = const.f64 4607182418800017408
    %fs = fadd.f64 %scale, %f1
    %fi = fptosi.i64 %fs
    %ld = load.i64 %acc_slot, align 8
    %fl64 = zext.i64 %flags
    %p64 = bitcast.i64 %buf
    %t1 = add.i64 %ld, %fi
    %t2 = add.i64 %t1, %fl64
    %out = xor.i64 %t2, %p64
    ret %out
}
"""

BAREMETAL_A64_KIR = """module "wave7_live_baremetal_a64"

data.used section ".rodata.vec" @vectors = "\\x01\\x02\\x03\\x04\\x05\\x06\\x07\\x08", align 8

fn.naked.used section ".text.boot" @boot_entry() -> () cc(c) {
entry():
    intrin.asm_barrier
    intrin.asm_nop
    intrin.asm_word 3573751871
    ret
}

fn @normal_fn(i64) -> (i64) cc(c) {
entry(i64 %x):
    ret %x
}
"""

BAREMETAL_X64_KIR = """module "wave7_live_baremetal_x64"

data.used section ".rodata.vec" @vectors = "\\x01\\x02\\x03\\x04\\x05\\x06\\x07\\x08", align 8

fn.naked.used section ".text.boot" @boot_entry() -> () cc(c) {
entry():
    intrin.asm_barrier
    intrin.asm_nop
    ret
}
"""


def find_tool(name: str, required: bool = True) -> list[str] | None:
    xcode_only = os.environ.get("KOVA_SIMULATE_XCODE_ONLY") == "1"
    if not xcode_only:
        direct = shutil.which(name)
        if direct:
            return [direct]
        for prefix in ("/opt/homebrew/opt/llvm/bin", "/usr/local/opt/llvm/bin"):
            cand = os.path.join(prefix, name)
            if os.path.isfile(cand) and os.access(cand, os.X_OK):
                return [cand]
    if sys.platform == "darwin":
        p = subprocess.run(["xcrun", "--find", name], capture_output=True, text=True)
        if p.returncode == 0 and p.stdout.strip():
            return [p.stdout.strip()]
    if required:
        raise RuntimeError(f"Required LLVM tool `{name}` not found on PATH or xcrun")
    return None


def verify_elf64_gnu_retain(obj_path: str, must_secs: list[str]) -> None:
    """Parse ELF64 section headers directly to assert EI_OSABI==GNU(3) and SHF_GNU_RETAIN(0x200000)."""
    raw = open(obj_path, "rb").read()
    assert raw[:4] == b"\x7fELF" and raw[4] == 2, f"{obj_path}: not ELF64"
    assert raw[7] == 3, f"{obj_path}: expected EI_OSABI=ELFOSABI_GNU(3), got {raw[7]}"
    e_shoff = struct.unpack_from("<Q", raw, 40)[0]
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", raw, 58)
    shstr_hdr = e_shoff + e_shstrndx * e_shentsize
    shstr_off = struct.unpack_from("<Q", raw, shstr_hdr + 24)[0]
    shstr_sz = struct.unpack_from("<Q", raw, shstr_hdr + 32)[0]
    shstrtab = raw[shstr_off : shstr_off + shstr_sz]
    found_flags: dict[str, int] = {}
    for i in range(e_shnum):
        off = e_shoff + i * e_shentsize
        sh_name, _sh_type, sh_flags = struct.unpack_from("<IIQ", raw, off)
        end = shstrtab.find(b"\x00", sh_name)
        nm = shstrtab[sh_name : end if end >= 0 else len(shstrtab)].decode("utf-8", errors="replace")
        found_flags[nm] = sh_flags
    for sec in must_secs:
        assert sec in found_flags, f"{obj_path}: missing section `{sec}` (got {list(found_flags)})"
        assert (found_flags[sec] & 0x200000) != 0, (
            f"{obj_path}: section `{sec}` missing SHF_GNU_RETAIN (0x200000), flags=0x{found_flags[sec]:x}"
        )


def run_cmd(cmd: list[str]) -> str:
    p = subprocess.run(cmd, capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError(f"Command failed ({p.returncode}): {' '.join(cmd)}\nSTDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}")
    return p.stdout


def disasm_inst_lines(dis_out: str) -> str:
    """Keep only disassembled instruction lines (`<hex-addr>: ...`), stripping `<path>: file format ...`
    header lines so random temp directory names (e.g. `/tmp/kova_wave7_*pop*`) can never falsely match."""
    lines = []
    for line in dis_out.splitlines():
        s = line.lstrip()
        colon = s.find(":")
        if colon > 0 and all(ch in "0123456789abcdefABCDEF" for ch in s[:colon]):
            lines.append(s[colon + 1 :])
    return "\n".join(lines)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--kova", default="kova", help="Path to kova binary")
    args = ap.parse_args()

    kova = args.kova
    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    dwarfdump = find_tool("llvm-dwarfdump")
    objdump = find_tool("llvm-objdump")
    readobj = find_tool("llvm-readobj", required=False)
    otool = find_tool("otool", required=False)
    nm_tool = find_tool("nm", required=False)
    assert dwarfdump is not None and objdump is not None

    # 1. Self-test tools/lldb_taut.py
    run_cmd([sys.executable, os.path.join(repo_root, "tools", "lldb_taut.py"), "--self-test"])
    print("  [PASS] tools/lldb_taut.py --self-test")

    with tempfile.TemporaryDirectory(prefix="kova_wave7_") as tmp:
        dw_kir = os.path.join(tmp, "dwarf.kir")
        bm_a64_kir = os.path.join(tmp, "bm_a64.kir")
        bm_x64_kir = os.path.join(tmp, "bm_x64.kir")
        open(dw_kir, "w", encoding="utf-8").write(DWARF_KIR)
        open(bm_a64_kir, "w", encoding="utf-8").write(BAREMETAL_A64_KIR)
        open(bm_x64_kir, "w", encoding="utf-8").write(BAREMETAL_X64_KIR)

        # 2. DWARF v5 verification across Mach-O ARM64, ELF64 AArch64, and ELF64 x86_64
        dwarf_targets = [
            ("aarch64", "macho_a64_dbg.o", ["DW_OP_reg", "DW_OP_regx", "DW_OP_fbreg"]),
            ("aarch64-linux", "elf_a64_dbg.o", ["DW_OP_reg", "DW_OP_regx", "DW_OP_fbreg"]),
            ("x86_64-linux", "elf_x64_dbg.o", ["DW_OP_reg", "DW_OP_fbreg"]),
        ]
        for tgt, out_name, must_ops in dwarf_targets:
            out_o = os.path.join(tmp, out_name)
            run_cmd([kova, "compile", dw_kir, tgt, out_o, "-O0", "-g"])
            ver = run_cmd(dwarfdump + ["--verify", out_o])
            assert "No errors." in ver, f"dwarfdump --verify unexpected output for {tgt}:\n{ver}"
            info = run_cmd(dwarfdump + ["--debug-info", out_o])
            for tok in [
                "DW_TAG_formal_parameter",
                "DW_TAG_variable",
                '"count"',
                '"scale"',
                '"flags"',
                '"buf"',
                '"acc_local"',
                '"sum_reg"',
                '"i64"',
                '"f64"',
                '"i32"',
                '"ptr"',
                "DW_AT_type",
                "DW_AT_location",
            ] + must_ops:
                assert tok in info, f"[{tgt}] missing `{tok}` in llvm-dwarfdump --debug-info:\n{info}"
            print(f"  [PASS] DWARF v5 --verify + typed params/locals ({tgt})")

        # 3. Bare-metal Mach-O ARM64: custom sections, S_ATTR_NO_DEAD_STRIP, zero-prologue naked + asm_word
        bm_macho = os.path.join(tmp, "bm_a64.macho.o")
        run_cmd([kova, "compile", bm_a64_kir, "aarch64", bm_macho, "-O2"])
        if readobj is not None:
            ro_m = run_cmd(readobj + ["--sections", "--symbols", bm_macho])
            for tok in ["__text_boot", "__rodata_vec", "NoDeadStrip", "_boot_entry", "_vectors"]:
                assert tok in ro_m, f"[macho-a64] missing `{tok}` in llvm-readobj:\n{ro_m}"
        else:
            assert otool is not None and nm_tool is not None, "Need llvm-readobj or Xcode otool+nm"
            ot_m = run_cmd(otool + ["-l", bm_macho])
            nm_m = run_cmd(nm_tool + ["-m", bm_macho])
            for tok in ["__text_boot", "__rodata_vec", "0x90000400", "0x10000000"]:
                assert tok in ot_m, f"[macho-a64] missing `{tok}` in otool -l:\n{ot_m}"
            for tok in ["(__TEXT,__text_boot)", "(__TEXT,__rodata_vec)", "[no dead strip]", "_boot_entry", "_vectors"]:
                assert tok in nm_m, f"[macho-a64] missing `{tok}` in nm -m:\n{nm_m}"
        dis_m = disasm_inst_lines(run_cmd(objdump + ["-d", "--section=__text_boot", bm_macho]))
        assert "nop" in dis_m and "yield" in dis_m and "ret" in dis_m, f"[macho-a64] bad naked disasm:\n{dis_m}"
        assert "stp" not in dis_m and "ldp" not in dis_m, f"[macho-a64] unexpected prologue/epilogue:\n{dis_m}"
        print("  [PASS] Bare-metal Mach-O ARM64 (custom sections, NoDeadStrip, naked nop+yield+ret)")

        # 4. Bare-metal ELF64 AArch64: `.text.boot`, `.rodata.vec`, `SHF_GNU_RETAIN`, naked nop+yield+ret
        bm_elf_a64 = os.path.join(tmp, "bm_a64.elf.o")
        run_cmd([kova, "compile", bm_a64_kir, "aarch64-linux", bm_elf_a64, "-O2"])
        if readobj is not None:
            ro_e = run_cmd(readobj + ["--sections", "--symbols", bm_elf_a64])
            for tok in [".text.boot", ".rodata.vec", "SHF_GNU_RETAIN", "boot_entry", "vectors"]:
                assert tok in ro_e, f"[elf64-a64] missing `{tok}` in llvm-readobj:\n{ro_e}"
        else:
            ht_e = run_cmd(objdump + ["-h", "-t", bm_elf_a64])
            for tok in [".text.boot", ".rodata.vec", "boot_entry", "vectors"]:
                assert tok in ht_e, f"[elf64-a64] missing `{tok}` in llvm-objdump -h -t:\n{ht_e}"
        verify_elf64_gnu_retain(bm_elf_a64, [".text.boot", ".rodata.vec"])
        dis_e = disasm_inst_lines(run_cmd(objdump + ["-d", "--section=.text.boot", bm_elf_a64]))
        assert "nop" in dis_e and "yield" in dis_e and "ret" in dis_e, f"[elf64-a64] bad naked disasm:\n{dis_e}"
        assert "stp" not in dis_e and "ldp" not in dis_e, f"[elf64-a64] unexpected prologue/epilogue:\n{dis_e}"
        print("  [PASS] Bare-metal ELF64 AArch64 (.text.boot, .rodata.vec, SHF_GNU_RETAIN, naked nop+yield+ret)")

        # 5. Bare-metal ELF64 x86_64: `.text.boot`, `.rodata.vec`, `SHF_GNU_RETAIN`, 0-prologue `nop; retq`
        bm_elf_x64 = os.path.join(tmp, "bm_x64.elf.o")
        run_cmd([kova, "compile", bm_x64_kir, "x86_64-linux", bm_elf_x64, "-O2"])
        if readobj is not None:
            ro_x = run_cmd(readobj + ["--sections", "--symbols", bm_elf_x64])
            for tok in [".text.boot", ".rodata.vec", "SHF_GNU_RETAIN", "boot_entry", "vectors"]:
                assert tok in ro_x, f"[elf64-x64] missing `{tok}` in llvm-readobj:\n{ro_x}"
        else:
            ht_x = run_cmd(objdump + ["-h", "-t", bm_elf_x64])
            for tok in [".text.boot", ".rodata.vec", "boot_entry", "vectors"]:
                assert tok in ht_x, f"[elf64-x64] missing `{tok}` in llvm-objdump -h -t:\n{ht_x}"
        verify_elf64_gnu_retain(bm_elf_x64, [".text.boot", ".rodata.vec"])
        dis_x = disasm_inst_lines(run_cmd(objdump + ["-d", "--section=.text.boot", bm_elf_x64]))
        assert "nop" in dis_x and "ret" in dis_x, f"[elf64-x64] bad naked disasm:\n{dis_x}"
        assert "push" not in dis_x and "pop" not in dis_x, f"[elf64-x64] unexpected push/pop in naked fn:\n{dis_x}"
        print("  [PASS] Bare-metal ELF64 x86_64 (.text.boot, .rodata.vec, SHF_GNU_RETAIN, naked nop+retq)")

        # 6. Multi-TU weak bss + strong data.mut live host link & run (Apple ld + ELF ld coalescing!)
        cc = shutil.which("clang") or shutil.which("cc") or shutil.which("gcc")
        host_tgt = None
        if sys.platform == "darwin" and os.uname().machine == "arm64":
            host_tgt = "aarch64"
        elif sys.platform.startswith("linux") and os.uname().machine in ("x86_64", "amd64"):
            host_tgt = "x86_64-linux"
        elif sys.platform.startswith("linux") and os.uname().machine in ("aarch64", "arm64"):
            host_tgt = "aarch64-linux"
        if cc and host_tgt:
            wk_a = os.path.join(tmp, "weak_a.kir")
            wk_b = os.path.join(tmp, "strong_b.kir")
            with open(wk_a, "w", encoding="utf-8") as f:
                f.write(
                    'module "wk_a"\n'
                    "weak bss @sep_global = 4, align 4\n"
                    "fn @read_sep() -> (i32) cc(c) {\n"
                    "entry():\n"
                    "    %p = sym_addr.ptr<as0> @sep_global\n"
                    "    %v = load.i32 %p, align 4\n"
                    "    ret %v\n"
                    "}\n"
                )
            with open(wk_b, "w", encoding="utf-8") as f:
                f.write(
                    'module "wk_b"\n'
                    'data.mut @sep_global = "*\\x00\\x00\\x00", align 4\n'
                    "extern fn @read_sep() -> (i32) cc(c)\n"
                    "fn @main() -> (i32) cc(c) {\n"
                    "entry():\n"
                    "    %v = call.i32 @read_sep()\n"
                    "    ret %v\n"
                    "}\n"
                )
            wk_a_o = os.path.join(tmp, "weak_a.o")
            wk_b_o = os.path.join(tmp, "strong_b.o")
            wk_exe = os.path.join(tmp, "weak_bss_link_test")
            run_cmd([kova, "compile", wk_a, host_tgt, wk_a_o, "-O2"])
            run_cmd([kova, "compile", wk_b, host_tgt, wk_b_o, "-O2"])
            run_cmd([cc, wk_a_o, wk_b_o, "-o", wk_exe])
            rc = subprocess.run([wk_exe]).returncode
            assert rc == 42, f"[weak-bss-link] expected rc=42, got {rc}"
            print(f"  [PASS] Multi-TU weak bss + strong data.mut live link & exec ({host_tgt}, rc=42)")

    print("ALL WAVE 7D DWARF v5 + BARE-METAL + LLDB CHECKS PASSED!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
