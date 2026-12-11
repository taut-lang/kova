#!/usr/bin/env python3
"""scripts/pgo_collect.py — Zero-Dependency Hardware & Deterministic Profile Collector -> Kova `.kpgo`

Supports five collection/processing modes across macOS, Linux, and Windows:
  1. `kir`               : Deterministic KIR interpreter profile via `kova profile`.
  2. `macos-sample`      : Parses macOS `sample` call-graph text into weighted `fn`/`edge` `.kpgo`.
  3. `linux-perf`        : Parses `perf script` hardware PMU stack samples into weighted `fn`/`edge` `.kpgo`.
  4. `live-macos-sample` : Launches a native binary, samples it live with macOS `/usr/bin/sample`, and emits `.kpgo`.
  5. `merge`             : Merges two or more `.kpgo` files (summing `fn`, `edge`, and `branch` counters like Go pprof / llvm-profdata).
"""

from __future__ import annotations

import argparse
import collections
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time


def clean_sym(sym: str) -> str:
    s = sym.strip()
    if s.startswith("_") and not s.startswith("__"):
        s = s[1:]
    s = s.split("+")[0].split("(")[0].strip()
    return s


def parse_perf_script(text: str) -> tuple[dict[str, int], dict[tuple[str, str], int]]:
    fn_w: dict[str, int] = collections.Counter()
    edge_w: dict[tuple[str, str], int] = collections.Counter()
    stack: list[str] = []

    def flush():
        if not stack:
            return
        fn_w[stack[0]] += 1
        for i in range(len(stack) - 1):
            callee, caller = stack[i], stack[i + 1]
            if caller != callee:
                edge_w[(caller, callee)] += 1
        stack.clear()

    for line in text.splitlines():
        if not line.strip():
            flush()
            continue
        m = re.match(r"^\s+[0-9a-fA-F]+\s+([^\s(]+)", line)
        if m:
            sym = clean_sym(m.group(1))
            if sym and sym != "[unknown]":
                stack.append(sym)
    flush()
    return fn_w, edge_w


def parse_macos_sample(text: str) -> tuple[dict[str, int], dict[tuple[str, str], int]]:
    fn_w: dict[str, int] = collections.Counter()
    edge_w: dict[tuple[str, str], int] = collections.Counter()
    ancestors: list[tuple[int, str]] = []
    for line in text.splitlines():
        m = re.match(r"^([ +!:|]*?)(\d+)\s+([^\s(]+)", line)
        if not m:
            continue
        depth = len(m.group(1))
        weight = int(m.group(2))
        sym = clean_sym(m.group(3))
        if not sym or sym.startswith("???"):
            continue
        while ancestors and ancestors[-1][0] >= depth:
            ancestors.pop()
        fn_w[sym] += weight
        if ancestors:
            caller = ancestors[-1][1]
            if caller != sym:
                edge_w[(caller, sym)] += weight
        ancestors.append((depth, sym))
    return fn_w, edge_w


def parse_kpgo_text(text: str) -> tuple[dict[str, int], dict[tuple[str, str], int], dict[tuple[str, int], list[int]]]:
    fn_w: dict[str, int] = collections.Counter()
    edge_w: dict[tuple[str, str], int] = collections.Counter()
    br_w: dict[tuple[str, int], list[int]] = {}
    for raw in text.splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        toks = line.split()
        if toks[0] == "fn" and len(toks) >= 3:
            fn_w[toks[1].lstrip("@")] += int(toks[2])
        elif toks[0] == "edge" and len(toks) >= 4:
            edge_w[(toks[1].lstrip("@"), toks[2].lstrip("@"))] += int(toks[3])
        elif toks[0] == "branch" and len(toks) >= 5:
            key = (toks[1].lstrip("@"), int(toks[2]))
            cur = br_w.setdefault(key, [0, 0])
            cur[0] += int(toks[3])
            cur[1] += int(toks[4])
    return fn_w, edge_w, br_w


def emit_kpgo(
    fn_w: dict[str, int],
    edge_w: dict[tuple[str, str], int],
    source: str,
    br_w: dict[tuple[str, int], list[int]] | None = None,
) -> str:
    lines = [f"# Kova .kpgo sample profile (collected from {source})"]
    for fn, w in sorted(fn_w.items(), key=lambda kv: (-kv[1], kv[0])):
        if w > 0:
            lines.append(f"fn @{fn} {w}")
    for (caller, callee), w in sorted(edge_w.items(), key=lambda kv: (-kv[1], kv[0])):
        if w > 0:
            lines.append(f"edge @{caller} @{callee} {w}")
    if br_w:
        for (fn, bb), (t_cnt, f_cnt) in sorted(br_w.items()):
            lines.append(f"branch @{fn} {bb} {t_cnt} {f_cnt}")
    return "\n".join(lines) + "\n"


def collect_live_macos_sample(cmd: list[str], duration_sec: int) -> tuple[dict[str, int], dict[tuple[str, str], int]]:
    sample_bin = shutil.which("sample")
    if not sample_bin:
        raise RuntimeError("`sample` not found (live-macos-sample requires macOS)")
    with tempfile.NamedTemporaryFile(prefix="kova_sample_", suffix=".txt", delete=False) as tf:
        sample_out = tf.name
    try:
        proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        time.sleep(0.02)
        if proc.poll() is None:
            subprocess.run(
                [sample_bin, str(proc.pid), str(max(1, duration_sec)), "1", "-file", sample_out],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                timeout=max(10, duration_sec + 10),
            )
        proc.wait(timeout=30)
        raw = open(sample_out, "r", encoding="utf-8", errors="replace").read() if os.path.exists(sample_out) else ""
        return parse_macos_sample(raw)
    finally:
        if os.path.exists(sample_out):
            os.unlink(sample_out)


def main() -> int:
    ap = argparse.ArgumentParser(description="Collect, convert, or merge execution profiles into Kova .kpgo")
    ap.add_argument(
        "--mode",
        choices=["kir", "macos-sample", "linux-perf", "live-macos-sample", "merge", "self-test"],
        required=True,
    )
    ap.add_argument("--kova", default=os.path.expanduser("~/.local/bin/kova"))
    ap.add_argument("--duration", type=int, default=1, help="Sample seconds for live-macos-sample")
    ap.add_argument("-o", "--out", default=None, help="Output .kpgo path (default: stdout)")
    ap.add_argument("inputs", nargs="*", help="Mode inputs")
    args = ap.parse_args()

    if args.mode == "self-test":
        perf_sample = "app 100 1.0:\n\t7f001 _hot_inner+0x10 (app)\n\t7f002 _outer_loop+0x20 (app)\n\n"
        fn_p, ed_p = parse_perf_script(perf_sample)
        assert fn_p["hot_inner"] == 1 and ed_p[("outer_loop", "hot_inner")] == 1
        mac_sample = "    100 _main (in app)\n      + 80 _worker (in app)\n"
        fn_m, ed_m = parse_macos_sample(mac_sample)
        assert fn_m["worker"] == 80 and ed_m[("main", "worker")] == 80
        k1 = emit_kpgo({"a": 10}, {("a", "b"): 5}, "t1", {("a", 2): [90, 10]})
        k2 = emit_kpgo({"a": 20, "b": 4}, {("a", "b"): 7}, "t2", {("a", 2): [10, 30]})
        f1, e1, b1 = parse_kpgo_text(k1 + k2)
        assert f1["a"] == 30 and f1["b"] == 4 and e1[("a", "b")] == 12 and b1[("a", 2)] == [100, 40]
        print("PGO-COLLECT SELF-TEST PASS (linux-perf + macos-sample + .kpgo merge)!")
        return 0

    if args.mode == "kir":
        if len(args.inputs) < 2:
            print("ERR: --mode kir expects <file.kir> <fn> [args...]", file=sys.stderr)
            return 1
        cmd = [args.kova, "profile", *args.inputs]
        if args.out:
            cmd += ["--out", args.out]
        return subprocess.run(cmd).returncode

    if args.mode == "live-macos-sample":
        if not args.inputs:
            print("ERR: --mode live-macos-sample expects <binary> [args...]", file=sys.stderr)
            return 1
        fn_w, edge_w = collect_live_macos_sample(args.inputs, args.duration)
        kpgo = emit_kpgo(fn_w, edge_w, "live-macos-sample")
    elif args.mode == "merge":
        if not args.inputs:
            print("ERR: --mode merge expects one or more .kpgo files", file=sys.stderr)
            return 1
        merged_fn: dict[str, int] = collections.Counter()
        merged_ed: dict[tuple[str, str], int] = collections.Counter()
        merged_br: dict[tuple[str, int], list[int]] = {}
        for path in args.inputs:
            f_i, e_i, b_i = parse_kpgo_text(open(path, "r", encoding="utf-8").read())
            merged_fn.update(f_i)
            merged_ed.update(e_i)
            for k, v in b_i.items():
                cur = merged_br.setdefault(k, [0, 0])
                cur[0] += v[0]
                cur[1] += v[1]
        kpgo = emit_kpgo(merged_fn, merged_ed, f"merge({len(args.inputs)})", merged_br)
    else:
        if not args.inputs:
            print(f"ERR: --mode {args.mode} expects <trace.txt>", file=sys.stderr)
            return 1
        raw = open(args.inputs[0], "r", encoding="utf-8", errors="replace").read()
        fn_w, edge_w = parse_perf_script(raw) if args.mode == "linux-perf" else parse_macos_sample(raw)
        kpgo = emit_kpgo(fn_w, edge_w, args.mode)

    if args.out:
        with open(args.out, "w", encoding="utf-8") as f:
            f.write(kpgo)
    else:
        sys.stdout.write(kpgo)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
