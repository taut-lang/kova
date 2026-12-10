#!/usr/bin/env python3
"""scripts/verify_smt_z3.py — Unbounded 64-Bit Z3 SMT-LIB2 Proof Replayer for Kova Track B+

Exports all 64-bit `QF_BV` proof obligations via `kova verify-rules --emit-smt <dir>`,
invokes `z3` on every `.smt2` file, and verifies:
  - Positive theorems (`01_*` .. `04_*`): Z3 returns exact `unsat` (PROVED for all 2^64 inputs!)
  - Negative soundness control (`05_neg_ctrl_*`): Z3 returns exact `sat` (counterexample found!)
"""

import os
import shutil
import subprocess
import sys
import tempfile


def main() -> int:
    kova = sys.argv[1] if len(sys.argv) > 1 else os.path.expanduser("~/.local/bin/kova")
    z3 = shutil.which("z3")
    if not z3:
        print("ERR: `z3` not found on PATH", file=sys.stderr)
        return 1

    with tempfile.TemporaryDirectory(prefix="kova_smt_") as tmp:
        proc = subprocess.run([kova, "verify-rules", "--emit-smt", tmp], capture_output=True, text=True)
        if proc.returncode != 0:
            print(proc.stderr or proc.stdout, file=sys.stderr)
            return proc.returncode

        files = sorted(f for f in os.listdir(tmp) if f.endswith(".smt2"))
        if not files:
            print("ERR: no .smt2 obligations exported", file=sys.stderr)
            return 1

        for fn in files:
            path = os.path.join(tmp, fn)
            expect_sat = "neg_ctrl" in fn
            zproc = subprocess.run([z3, "-smt2", path], capture_output=True, text=True, timeout=30)
            verdict = zproc.stdout.strip().splitlines()[0] if zproc.stdout.strip() else ""
            expected = "sat" if expect_sat else "unsat"
            if zproc.returncode != 0 or verdict != expected:
                print(f"FAIL {fn}: expected `{expected}`, got `{verdict}` (rc={zproc.returncode})", file=sys.stderr)
                if zproc.stderr:
                    print(zproc.stderr, file=sys.stderr)
                return 2
            tag = "NEG-CTRL REFUTED (sat)" if expect_sat else "PROVED 2^64 (unsat)"
            print(f"  [Z3 64-bit] {fn:<38} -> {tag}")

    print(f"Z3 64-BIT SMT REPLAY PASS: {len(files)}/{len(files)} obligations verified!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
