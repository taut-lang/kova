#!/usr/bin/env python3
"""scripts/autotune.py — Zero-Dependency Multi-Round Strategy Autotuner for Kova v0.11.0+

Explores Kova's centralized `OptTuning` surface (`--tune k=v,...`) and optional Go-style
`.kpgo` sample profile (`--pgo <file.kpgo>`) across two structured rounds:
  - Round 1: Curated strategy presets (default -O2, Pre-RA sched on/off, cold-trap on/off,
             narrow/wide inline budget, loop opt on/off, -Oz size mode, optional PGO).
  - Round 2: Coordinate local search around the Round-1 winner over high-leverage knobs.

Every candidate is verified bit-exact (stdout + exit code) against the Round-0 baseline
(Fail-Closed!). Reports compile time, binary size, median runtime, speedup, and winning flags.

Usage:
  python3 scripts/autotune.py                         # runs built-in mixed loop+inline KIR suite
  python3 scripts/autotune.py path/to/app.kir         # tunes a specific KIR module
  python3 scripts/autotune.py app.kir --pgo app.kpgo --target aarch64 --runs 5
"""

import argparse
import os
import platform
import statistics
import subprocess
import sys
import tempfile
import time

DEFAULT_KIR = """module "autotune_kernel"
fn @mix_step(i64, i64, i64) -> (i64) cc(c) {
entry(i64 %acc, i64 %i, i64 %k):
    %m = mul.i64 %i, %k
    %x = xor.i64 %acc, %m
    %c7 = const.i64 7
    %r = add.ovf.i64 %x, %c7
    ret %r
}
fn @main() -> (i64) cc(c) {
entry():
    %c0 = const.i64 0
    %c1 = const.i64 1
    %c13 = const.i64 13
    %n = const.i64 30000000
    jmp loop(%c0, %c0)
loop(i64 %i, i64 %acc):
    %cond = icmp.slt %i, %n
    br %cond, body(), exit(%acc)
body():
    %acc2 = call.i64 @mix_step(%acc, %i, %c13)
    %i2 = add.ovf.i64 %i, %c1
    jmp loop(%i2, %acc2)
exit(i64 %res):
    ret %res
}
"""

DEFAULT_KPGO = """# Go-style offline sample profile for autotune_kernel
fn @main 1000
fn @mix_step 950
edge @main @mix_step 950
branch @main 1 99
"""


def find_kova_bin(explicit: str | None) -> str:
    if explicit:
        return explicit
    for cand in [
        os.path.expanduser("~/.local/bin/kova"),
        os.path.join(os.path.dirname(__file__), "..", "kova"),
        "kova",
    ]:
        if os.path.isfile(cand) and os.access(cand, os.X_OK):
            return cand
    return "kova"


def eval_candidate(
    kova: str,
    kir_path: str,
    target: str,
    name: str,
    extra_args: list[str],
    runs: int,
    tmp_dir: str,
    expected_rc: int | None,
    expected_out: str | None,
) -> dict:
    out_bin = os.path.join(tmp_dir, f"cand_{abs(hash((name, tuple(extra_args)))) % 10**9}")
    cmd = [kova, "exe", kir_path, target, out_bin, "--print-ret", *extra_args]
    t0 = time.perf_counter()
    cproc = subprocess.run(cmd, capture_output=True, text=True)
    compile_ms = (time.perf_counter() - t0) * 1000.0
    if cproc.returncode != 0:
        return {
            "name": name,
            "args": extra_args,
            "ok": False,
            "error": (cproc.stderr or cproc.stdout).strip().splitlines()[-1] if (cproc.stderr or cproc.stdout) else f"rc={cproc.returncode}",
        }
    bin_bytes = os.path.getsize(out_bin)

    # Warmup + timed runs
    timings_ms: list[float] = []
    last_out = ""
    last_rc = 0
    for r in range(runs + 1):
        rt0 = time.perf_counter()
        rproc = subprocess.run([out_bin], capture_output=True, text=True)
        dt = (time.perf_counter() - rt0) * 1000.0
        last_rc = rproc.returncode
        last_out = rproc.stdout.strip()
        if expected_rc is not None and (last_rc != expected_rc or last_out != expected_out):
            return {
                "name": name,
                "args": extra_args,
                "ok": False,
                "error": f"PARITY MISMATCH: got rc={last_rc} out={last_out!r} != baseline rc={expected_rc} out={expected_out!r}",
            }
        if r > 0:
            timings_ms.append(dt)

    try:
        os.remove(out_bin)
    except OSError:
        pass

    return {
        "name": name,
        "args": extra_args,
        "ok": True,
        "compile_ms": compile_ms,
        "bin_bytes": bin_bytes,
        "run_ms": statistics.median(timings_ms),
        "rc": last_rc,
        "stdout": last_out,
    }


def default_host_target() -> str:
    sys_name = platform.system().lower()
    mach = platform.machine().lower()
    if sys_name == "darwin":
        return "aarch64" if mach in ("arm64", "aarch64") else "x86_64"
    if sys_name == "linux":
        if mach in ("aarch64", "arm64"):
            return "aarch64-linux"
        if mach in ("riscv64",):
            return "riscv64-linux"
        return "x86_64-linux"
    if sys_name == "windows":
        return "aarch64-windows" if mach in ("arm64", "aarch64") else "x86_64-windows"
    return "aarch64"


def main() -> int:
    ap = argparse.ArgumentParser(description="Kova multi-round strategy autotuner")
    ap.add_argument("kir", nargs="?", default=None, help="Path to .kir workload (default: built-in kernel)")
    ap.add_argument("--kova", default=None, help="Path to kova binary")
    ap.add_argument("--target", default=default_host_target(), help="Target name (default: host target)")
    ap.add_argument("--pgo", default=None, help="Optional .kpgo sample profile")
    ap.add_argument("--runs", type=int, default=3, help="Timed executions per candidate (default: 3)")
    args = ap.parse_args()

    kova = find_kova_bin(args.kova)
    with tempfile.TemporaryDirectory(prefix="kova_autotune_") as tmp:
        kir_path = args.kir
        pgo_path = args.pgo
        if kir_path is None:
            kir_path = os.path.join(tmp, "autotune_kernel.kir")
            with open(kir_path, "w") as f:
                f.write(DEFAULT_KIR)
            if pgo_path is None:
                pgo_path = os.path.join(tmp, "autotune_kernel.kpgo")
                with open(pgo_path, "w") as f:
                    f.write(DEFAULT_KPGO)

        # Round 0: Baseline
        base = eval_candidate(kova, kir_path, args.target, "baseline (-O2)", ["-O2"], args.runs, tmp, None, None)
        if not base["ok"]:
            print(f"ERROR: baseline failed: {base['error']}", file=sys.stderr)
            return 1
        exp_rc, exp_out = base["rc"], base["stdout"]
        results = [base]

        # Round 1: Curated strategy presets
        r1_cands: list[tuple[str, list[str]]] = [
            ("o2 + pre-ra sched", ["-O2", "--tune", "enable_sched=true"]),
            ("o2 + 2x unroll(8)", ["-O2", "--tune", "unroll_max_insts=8"]),
            ("o2 - cold traps", ["-O2", "--tune", "cold_trap_outlining=false"]),
            ("o2 tight inline(16)", ["-O2", "--tune", "inline_budget=16"]),
            ("o2 wide inline(128)", ["-O2", "--tune", "inline_budget=128"]),
            ("o2 no loop-opt", ["-O2", "--tune", "enable_loop_opt=false"]),
            ("o2 no cfg-opt", ["-O2", "--tune", "enable_cfg_opt=false"]),
            ("oz size mode", ["-Oz"]),
        ]
        if pgo_path:
            r1_cands.append(("o2 + .kpgo profile", ["-O2", "--pgo", pgo_path]))

        for name, extra in r1_cands:
            res = eval_candidate(kova, kir_path, args.target, name, extra, args.runs, tmp, exp_rc, exp_out)
            results.append(res)
            if not res["ok"]:
                print(f"FAIL-CLOSED REJECT [{name}]: {res['error']}", file=sys.stderr)
                return 2

        # Round 2: Local coordinate refinement around fastest Round-1 winner
        ok_r1 = [r for r in results if r["ok"]]
        winner1 = min(ok_r1, key=lambda r: r["run_ms"])
        base_extra = list(winner1["args"])
        r2_probes = [
            ("r2: lsr=2,licm=4", ["--tune", "lsr_max_loop_params=2,licm_max_nonconst=4"]),
            ("r2: lsr=6,licm=12", ["--tune", "lsr_max_loop_params=6,licm_max_nonconst=12"]),
            ("r2: ifcvt_bias=false", ["--tune", "ifcvt_respect_bias=false"]),
        ]
        for name, probe in r2_probes:
            res = eval_candidate(kova, kir_path, args.target, name, base_extra + probe, args.runs, tmp, exp_rc, exp_out)
            results.append(res)
            if not res["ok"]:
                print(f"FAIL-CLOSED REJECT [{name}]: {res['error']}", file=sys.stderr)
                return 2

        # Print ranked summary
        base_ms = base["run_ms"]
        print(f"Kova Autotuner — workload={os.path.basename(kir_path)} target={args.target} baseline_out={exp_out!r}")
        print(f"{'Candidate':<24} {'Compile(ms)':>11} {'Size(B)':>9} {'Run(ms)':>10} {'Speedup':>9}")
        print("-" * 68)
        for r in sorted(results, key=lambda x: x["run_ms"]):
            sp = base_ms / r["run_ms"] if r["run_ms"] > 0 else 1.0
            print(f"{r['name']:<24} {r['compile_ms']:>11.2f} {r['bin_bytes']:>9d} {r['run_ms']:>10.2f} {sp:>8.2f}x")
        best = min(results, key=lambda x: x["run_ms"])
        print("-" * 68)
        print(f"BEST: {best['name']} ({best['run_ms']:.2f}ms, {base_ms / best['run_ms']:.2f}x vs baseline)")
        print(f"FLAGS: {' '.join(best['args'])}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
