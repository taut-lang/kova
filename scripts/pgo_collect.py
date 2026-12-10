#!/usr/bin/env python3
"""scripts/pgo_collect.py — Zero-Dependency Profile Collector -> Kova `.kpgo` Generator

Supports three collection modes so PGO works identically across macOS, Linux, and Windows:
  1. `kir`          : Runs `kova profile <app.kir> <fn> [args...]` to emit exact `fn`/`edge`/`branch` `.kpgo`.
  2. `macos-sample` : Converts macOS `sample` call-graph text into weighted `fn`/`edge` `.kpgo`.
  3. `linux-perf`   : Converts `perf script` stack samples into weighted `fn`/`edge` `.kpgo`.

Usage:
  python3 scripts/pgo_collect.py --mode kir examples/sum_loop.kir sum_to 100 -o app.kpgo
  python3 scripts/pgo_collect.py --mode linux-perf perf_script.txt -o app.kpgo
  python3 scripts/pgo_collect.py --mode macos-sample sample.txt -o app.kpgo
"""

import argparse
import collections
import os
import re
import subprocess
import sys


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
    # Tree lines look like: "    + 123 foo  (in app) ..."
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


def emit_kpgo(fn_w: dict[str, int], edge_w: dict[tuple[str, str], int], source: str) -> str:
    lines = [f"# Kova .kpgo sample profile (collected from {source})"]
    for fn, w in sorted(fn_w.items(), key=lambda kv: (-kv[1], kv[0])):
        if w > 0:
            lines.append(f"fn @{fn} {w}")
    for (caller, callee), w in sorted(edge_w.items(), key=lambda kv: (-kv[1], kv[0])):
        if w > 0:
            lines.append(f"edge @{caller} @{callee} {w}")
    return "\n".join(lines) + "\n"


def main() -> int:
    ap = argparse.ArgumentParser(description="Collect or convert execution profiles into Kova .kpgo")
    ap.add_argument("--mode", choices=["kir", "macos-sample", "linux-perf"], required=True)
    ap.add_argument("--kova", default=os.path.expanduser("~/.local/bin/kova"))
    ap.add_argument("-o", "--out", default=None, help="Output .kpgo path (default: stdout)")
    ap.add_argument("inputs", nargs="+", help="Mode inputs (`kir`: <file.kir> <fn> [args...]; others: <trace.txt>)")
    args = ap.parse_args()

    if args.mode == "kir":
        if len(args.inputs) < 2:
            print("ERR: --mode kir expects <file.kir> <fn> [args...]", file=sys.stderr)
            return 1
        cmd = [args.kova, "profile", *args.inputs]
        if args.out:
            cmd += ["--out", args.out]
        return subprocess.run(cmd).returncode

    with open(args.inputs[0], "r", encoding="utf-8", errors="replace") as f:
        raw = f.read()
    if args.mode == "linux-perf":
        fn_w, edge_w = parse_perf_script(raw)
    else:
        fn_w, edge_w = parse_macos_sample(raw)

    kpgo = emit_kpgo(fn_w, edge_w, args.mode)
    if args.out:
        with open(args.out, "w", encoding="utf-8") as f:
            f.write(kpgo)
    else:
        sys.stdout.write(kpgo)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
