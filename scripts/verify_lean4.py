#!/usr/bin/env python3
"""scripts/verify_lean4.py — Independent Lean 4 Kernel Audit for Kova Encoders & Rule Prover

Exports Lean 4 theorem suites via `taut check --export-lean4` for all Kova ISA
encoders, rule prover, and formal proof modules, verifies every certificate with
`taut verify-proofs --solver lean4` and audits `#print axioms` in parallel across
isolated temp dirs (LPT-scheduled so the largest modules start immediately) to
confirm 0 errors, 0 `sorry`, and 0 disallowed axioms.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

MODULES = [
    ("target/aarch64/aarch64.taut", 895),
    ("target/riscv32/riscv32.taut", 27),
    ("target/riscv64/riscv64.taut", 294),
    ("target/xtensa/xtensa.taut", 144),
    ("target/x86_64/x86_64.taut", 64),
    ("target/arm32/arm32.taut", 75),
    ("verify/rule_prover.taut", 720),
    ("ir/abstract_proofs.taut", 10),
    ("opt/proofs/opt_proofs.taut", 175),
    ("backend/obj/proofs/obj_proofs.taut", 190),
    ("backend/runtime/proofs/rt_proofs.taut", 35),
    ("backend/emit/a64/proofs/uxtw_proofs.taut", 130),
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
    out_dir: str,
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
    check_path = os.path.join(out_dir, "audit.axioms.lean")
    with open(check_path, "w", encoding="utf-8") as f:
        f.write(src)
        f.write("\n")
        for thm in theorems:
            f.write(f"#print axioms {module_name}.{thm}\n")
    proc = subprocess.run([lean_bin, "-j", "1", check_path], capture_output=True, text=True, timeout=360)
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


def run_verify_proofs(taut: str, repo_root: str, mod_rel: str, tmp_dir: str) -> None:
    ver = subprocess.run(
        [taut, "verify-proofs", tmp_dir, "--solver", "lean4"],
        cwd=repo_root,
        capture_output=True,
        text=True,
        timeout=360,
    )
    if ver.returncode != 0:
        raise RuntimeError(f"FAIL verify-proofs {mod_rel}:\n{ver.stderr or ver.stdout}")


def run_audit_exported(
    lean: str,
    mod_rel: str,
    spec_path: str,
    ax_dir: str,
    module_name: str,
    theorems: list[str],
) -> int:
    ax_checked = audit_axioms(lean, spec_path, ax_dir, module_name, theorems)
    if ax_checked != len(theorems):
        raise RuntimeError(f"FAIL {mod_rel}: axiom audit checked {ax_checked} != {len(theorems)} theorems")
    return ax_checked


def run_audit_standalone(
    lean: str,
    repo_root: str,
    lean_rel: str,
    mod_ns: str,
    thms: list[str],
    tmp_dir: str,
) -> int:
    abs_lean = os.path.join(repo_root, lean_rel)
    ax_checked = audit_axioms(lean, abs_lean, tmp_dir, mod_ns, thms, STANDARD_AXIOMS_ONLY)
    if ax_checked != len(thms):
        raise RuntimeError(f"FAIL {lean_rel}: axiom audit checked {ax_checked} != {len(thms)} theorems")
    return ax_checked


def main() -> int:
    ap = argparse.ArgumentParser(description="Independent Lean 4 Kernel Audit for Kova")
    ap.add_argument(
        "-j",
        "--jobs",
        type=int,
        default=min(4, max(1, os.cpu_count() or 2)),
        help="Parallel Lean 4 verification workers (default: min(4, cpu_count))",
    )
    args = ap.parse_args()
    jobs = max(1, args.jobs)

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

    with tempfile.TemporaryDirectory(prefix="kova_lean4_suite_") as root_tmp:
        # Phase 1: Export all Taut modules into isolated directories (sequential to avoid cache races)
        exported: list[tuple[int, str, str, str, str, list[str]]] = []
        for idx, (mod_rel, min_expected) in enumerate(MODULES):
            mod_tmp = os.path.join(root_tmp, f"mod_{idx:02d}")
            ax_tmp = os.path.join(root_tmp, f"ax_{idx:02d}")
            os.makedirs(mod_tmp, exist_ok=True)
            os.makedirs(ax_tmp, exist_ok=True)
            exp = subprocess.run(
                [taut, "check", "--export-lean4", mod_tmp, mod_rel],
                cwd=repo_root,
                capture_output=True,
                text=True,
                timeout=360,
            )
            if exp.returncode != 0:
                print(f"FAIL export {mod_rel}:\n{exp.stderr or exp.stdout}", file=sys.stderr)
                return 2
            manifest_path = os.path.join(mod_tmp, "lean4_manifest.json")
            manifest = json.load(open(manifest_path, "r", encoding="utf-8"))
            theorems = [t["lean_theorem_name"] for t in manifest.get("obligations", [])]
            count = len(theorems)
            if count < min_expected:
                print(
                    f"FAIL {mod_rel}: expected >= {min_expected} Lean 4 theorems, got {count}",
                    file=sys.stderr,
                )
                return 2
            exported.append((idx, mod_rel, mod_tmp, ax_tmp, manifest["module_name"], theorems))

        # Phase 2: LPT-schedule `verify-proofs --solver lean4` + `#print axioms` in parallel
        # across completely separate directories so largest modules start at t=0.
        ver_futs: dict[int, object] = {}
        ax_futs: dict[int, object] = {}
        raw_futs: list[tuple[str, list[str], object]] = []

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for idx, mod_rel, mod_tmp, ax_tmp, module_name, theorems in sorted(
                exported, key=lambda item: len(item[5]), reverse=True
            ):
                spec_path = os.path.join(mod_tmp, "TautSpec.lean")
                ver_futs[idx] = pool.submit(run_verify_proofs, taut, repo_root, mod_rel, mod_tmp)
                ax_futs[idx] = pool.submit(
                    run_audit_exported, lean, mod_rel, spec_path, ax_tmp, module_name, theorems
                )
            for sidx, (lean_rel, mod_ns, thms) in enumerate(STANDALONE_LEAN_MODULES):
                raw_tmp = os.path.join(root_tmp, f"raw_{sidx:02d}")
                os.makedirs(raw_tmp, exist_ok=True)
                raw_futs.append(
                    (
                        lean_rel,
                        thms,
                        pool.submit(run_audit_standalone, lean, repo_root, lean_rel, mod_ns, thms, raw_tmp),
                    )
                )

            # Collect results in deterministic module order
            for idx, mod_rel, _, _, _, theorems in exported:
                try:
                    ver_futs[idx].result()
                    ax_checked = ax_futs[idx].result()
                except Exception as exc:
                    print(str(exc), file=sys.stderr)
                    return 2
                count = len(theorems)
                total_theorems += count
                total_axiom_checked += ax_checked
                print(
                    f"  [Lean 4] {mod_rel:<32} -> PASS ({count}/{count} theorems, "
                    f"{ax_checked} #print axioms clean, 0 sorry)"
                )

            for lean_rel, thms, fut in raw_futs:
                try:
                    ax_checked = fut.result()
                except Exception as exc:
                    print(str(exc), file=sys.stderr)
                    return 2
                total_theorems += len(thms)
                total_axiom_checked += ax_checked
                print(
                    f"  [Lean 4] {lean_rel:<32} -> PASS ({len(thms)}/{len(thms)} theorems, "
                    f"{ax_checked} #print axioms clean [std-only], 0 sorry)"
                )

    print(
        f"LEAN 4 KERNEL AUDIT PASS: {total_theorems}/{total_theorems} theorems verified "
        f"({total_axiom_checked} axiom checks clean, 0 sorry, 0 disallowed axioms, jobs={jobs})!"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
