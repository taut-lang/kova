#!/usr/bin/env python3
"""scripts/verify_lean4.py — Independent Lean 4 Kernel Audit for Kova Encoders & Rule Prover

Exports Lean 4 theorem suites via `taut check --export-lean4` for all 5 Kova ISA
encoders plus the algebraic rewrite rule prover, verifies every certificate with
`taut verify-proofs --solver lean4`, and audits `#print axioms` on every exported
theorem to confirm 0 errors, 0 `sorry`, and 0 disallowed axioms.
"""

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

MODULES = [
    ("target/aarch64/aarch64.taut", 890),
    ("target/riscv32/riscv32.taut", 27),
    ("target/riscv64/riscv64.taut", 294),
    ("target/xtensa/xtensa.taut", 144),
    ("target/x86_64/x86_64.taut", 64),
    ("target/arm32/arm32.taut", 75),
    ("verify/rule_prover.taut", 720),
    ("ir/abstract_proofs.taut", 10),
    ("opt/proofs/opt_proofs.taut", 135),
    ("backend/obj/proofs/obj_proofs.taut", 175),
    ("backend/runtime/proofs/rt_proofs.taut", 35),
    ("backend/emit/a64/proofs/uxtw_proofs.taut", 110),
    ("mod_wasm/proofs/wasm_proofs.taut", 26),
]

STANDALONE_LEAN_MODULES = [
    (
        "opt/proofs/divconst_lean4.lean",
        "KovaDivConst",
        [
            "udiv_pow2_sound",
            "urem_pow2_sound",
            "udiv_big_sound",
            "urem_big_sound",
            "udiv_magic_sound",
            "udiv_magic_add_mid",
            "udiv_magic_add_sound",
            "urem_from_udiv_sound",
            "sdiv_int_min_sound",
            "sdiv_neg_divisor_sound",
            "sdiv_pow2_sound",
            "sdiv_magic_pos_sound",
            "sdiv_magic_neg_sound",
            "srem_from_sdiv_sound",
        ],
    ),
]

ALLOWED_AXIOMS = {
    "propext",
    "Classical.choice",
    "Quot.sound",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
}

STANDARD_AXIOMS_ONLY = {
    "propext",
    "Classical.choice",
    "Quot.sound",
}


def audit_axioms(
    lean_bin: str,
    spec_path: str,
    module_name: str,
    theorems: list[str],
    allowed_axioms: set[str] | None = None,
) -> int:
    allowed = allowed_axioms if allowed_axioms is not None else ALLOWED_AXIOMS
    src = open(spec_path, "r", encoding="utf-8").read()
    no_block_comments = re.sub(r"/-.*?-/", "", src, flags=re.S)
    code_only = "\n".join(re.sub(r"--.*$", "", line) for line in no_block_comments.splitlines())
    if re.search(r"\bsorry\b", code_only):
        raise RuntimeError(f"found `sorry` in code of {spec_path}")
    check_path = spec_path + ".axioms.lean"
    with open(check_path, "w", encoding="utf-8") as f:
        f.write(src)
        f.write("\n")
        for thm in theorems:
            f.write(f"#print axioms {module_name}.{thm}\n")
    proc = subprocess.run([lean_bin, check_path], capture_output=True, text=True, timeout=180)
    if proc.returncode != 0:
        raise RuntimeError(f"lean axiom audit failed:\n{proc.stdout}\n{proc.stderr}")
    checked = 0
    for m in re.finditer(r"^'([^']+)' does not depend on any axioms", proc.stdout, flags=re.M):
        checked += 1
    for m in re.finditer(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", proc.stdout, flags=re.M | re.S):
        checked += 1
        axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
        bad = [a for a in axs if a not in allowed]
        if bad:
            raise RuntimeError(f"theorem {m.group(1)} uses disallowed axiom(s): {bad}")
    return checked


def main() -> int:
    taut = shutil.which("taut")
    lean = shutil.which("lean")
    if not taut:
        print("ERR: `taut` not found on PATH", file=sys.stderr)
        return 1
    if not lean:
        print("ERR: `lean` not found on PATH", file=sys.stderr)
        return 1

    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    total_theorems = 0
    total_axiom_checked = 0

    for mod_rel, min_expected in MODULES:
        with tempfile.TemporaryDirectory(prefix="kova_lean4_") as tmp:
            exp = subprocess.run(
                [taut, "check", "--export-lean4", tmp, mod_rel],
                cwd=repo_root,
                capture_output=True,
                text=True,
                timeout=180,
            )
            if exp.returncode != 0:
                print(f"FAIL export {mod_rel}:\n{exp.stderr or exp.stdout}", file=sys.stderr)
                return 2

            manifest_path = os.path.join(tmp, "lean4_manifest.json")
            spec_path = os.path.join(tmp, "TautSpec.lean")
            manifest = json.load(open(manifest_path, "r", encoding="utf-8"))
            theorems = [t["lean_theorem_name"] for t in manifest.get("obligations", [])]
            count = len(theorems)
            if count < min_expected:
                print(
                    f"FAIL {mod_rel}: expected >= {min_expected} Lean 4 theorems, got {count}",
                    file=sys.stderr,
                )
                return 2

            ver = subprocess.run(
                [taut, "verify-proofs", tmp, "--solver", "lean4"],
                cwd=repo_root,
                capture_output=True,
                text=True,
                timeout=180,
            )
            if ver.returncode != 0:
                print(f"FAIL verify-proofs {mod_rel}:\n{ver.stderr or ver.stdout}", file=sys.stderr)
                return 2

            module_name = manifest["module_name"]
            ax_checked = audit_axioms(lean, spec_path, module_name, theorems)
            if ax_checked != count:
                print(
                    f"FAIL {mod_rel}: axiom audit checked {ax_checked} != {count} theorems",
                    file=sys.stderr,
                )
                return 2
            total_theorems += count
            total_axiom_checked += ax_checked
            print(
                f"  [Lean 4] {mod_rel:<32} -> PASS ({count}/{count} theorems, "
                f"{ax_checked} #print axioms clean, 0 sorry)"
            )

    for lean_rel, mod_ns, thms in STANDALONE_LEAN_MODULES:
        abs_lean = os.path.join(repo_root, lean_rel)
        with tempfile.TemporaryDirectory(prefix="kova_lean4_raw_") as tmp:
            copy_path = os.path.join(tmp, os.path.basename(lean_rel))
            shutil.copyfile(abs_lean, copy_path)
            ax_checked = audit_axioms(lean, copy_path, mod_ns, thms, STANDARD_AXIOMS_ONLY)
            if ax_checked != len(thms):
                print(
                    f"FAIL {lean_rel}: axiom audit checked {ax_checked} != {len(thms)} theorems",
                    file=sys.stderr,
                )
                return 2
            total_theorems += len(thms)
            total_axiom_checked += ax_checked
            print(
                f"  [Lean 4] {lean_rel:<32} -> PASS ({len(thms)}/{len(thms)} theorems, "
                f"{ax_checked} #print axioms clean [std-only], 0 sorry)"
            )

    print(
        f"LEAN 4 KERNEL AUDIT PASS: {total_theorems}/{total_theorems} theorems verified "
        f"({total_axiom_checked} axiom checks clean, 0 sorry, 0 disallowed axioms)!"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
