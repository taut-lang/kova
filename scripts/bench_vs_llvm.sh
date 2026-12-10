#!/usr/bin/env bash
# scripts/bench_vs_llvm.sh — Real Apple Silicon A/B Benchmark: Kova vs LLVM (`taut --backend kova` vs `--backend llvm`)
# Measures compile latency, binary size, and native execution runtime across 3 real workloads:
#   1. Integer loop arithmetic (`sum_loop`)
#   2. Native floating-point FMA loop (`fp_bench`, exercising Step 3 direct d0..d31 allocation!)
#   3. Multi-block call-heavy workload (`inline_bench`, exercising Step 4 multi-block inlining & fusion!)
set -euo pipefail
export PATH="/Users/lijie/.local/bin:/opt/homebrew/bin:$PATH"

TMP_DIR="$(mktemp -d /tmp/kova_bench_XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

cat > "$TMP_DIR/bench_int.taut" <<'EOF'
fn sum_work(n Int) Int {
    var i = 0
    var acc = 0
    while i < n {
        acc = acc + (i * 3) + 1
        i += 1
    }
    acc
}
fn main() Int {
    sum_work(20000000)
}
EOF

cat > "$TMP_DIR/bench_fp.taut" <<'EOF'
fn fp_work(n Int) Int {
    var i = 0
    var acc = 0.0
    var step = 1.000001
    while i < n {
        acc = acc + step * 0.5
        i += 1
    }
    acc as Int
}
fn main() Int {
    fp_work(10000000)
}
EOF

cat > "$TMP_DIR/bench_inline.taut" <<'EOF'
fn clamp_step(x Int, hi Int) Int {
    let nx = x + 1
    if nx > hi { hi } else { nx }
}
fn run_work(n Int) Int {
    var i = 0
    var acc = 0
    while i < n {
        acc = acc + clamp_step(i & 15, 10)
        i += 1
    }
    acc
}
fn main() Int {
    run_work(10000000)
}
EOF

echo "=== Kova vs LLVM Benchmark (Apple Silicon ARM64, -O2) ==="
printf "%-14s | %-12s | %-12s | %-10s | %-10s | %-10s | %-10s\n" \
    "Workload" "Kova Build" "LLVM Build" "Kova Size" "LLVM Size" "Kova Run" "LLVM Run"
echo "---------------+--------------+--------------+------------+------------+------------+-----------"

for name in bench_int bench_fp bench_inline; do
    src="$TMP_DIR/${name}.taut"
    bin_k="$TMP_DIR/${name}_kova"
    bin_l="$TMP_DIR/${name}_llvm"

    # Measure compile latency in milliseconds using python3 perf_counter
    k_build_ms=$(python3 - "$src" "$bin_k" <<'PY'
import subprocess, sys, time
t0 = time.perf_counter()
r = subprocess.run(["taut", "build", sys.argv[1], "--backend", "kova", "--opt", "O2", "-o", sys.argv[2]], capture_output=True, text=True)
t1 = time.perf_counter()
if r.returncode != 0:
    sys.stderr.write(r.stderr)
    sys.exit(r.returncode)
print(f"{(t1 - t0) * 1000:.1f}ms")
PY
)
    l_build_ms=$(python3 - "$src" "$bin_l" <<'PY'
import subprocess, sys, time
t0 = time.perf_counter()
r = subprocess.run(["taut", "build", sys.argv[1], "--backend", "llvm", "--opt", "O2", "-o", sys.argv[2]], capture_output=True, text=True)
t1 = time.perf_counter()
if r.returncode != 0:
    sys.stderr.write(r.stderr)
    sys.exit(r.returncode)
print(f"{(t1 - t0) * 1000:.1f}ms")
PY
)
    k_sz=$(stat -f%z "$bin_k")
    l_sz=$(stat -f%z "$bin_l")

    k_run_info=$(python3 - "$bin_k" <<'PY'
import statistics, subprocess, sys, time
# 1 warmup run (avoids one-time macOS AMFI/Gatekeeper cold scan skew) + median of 5 steady runs
out = subprocess.run([sys.argv[1]], capture_output=True, text=True, check=True).stdout.strip()
runs = []
for _ in range(5):
    t0 = time.perf_counter()
    subprocess.run([sys.argv[1]], capture_output=True, text=True, check=True)
    runs.append((time.perf_counter() - t0) * 1000)
print(f"{statistics.median(runs):.1f}ms|{out}")
PY
)
    l_run_info=$(python3 - "$bin_l" <<'PY'
import statistics, subprocess, sys, time
out = subprocess.run([sys.argv[1]], capture_output=True, text=True, check=True).stdout.strip()
runs = []
for _ in range(5):
    t0 = time.perf_counter()
    subprocess.run([sys.argv[1]], capture_output=True, text=True, check=True)
    runs.append((time.perf_counter() - t0) * 1000)
print(f"{statistics.median(runs):.1f}ms|{out}")
PY
)
    k_run_ms="${k_run_info%%|*}"
    k_out="${k_run_info#*|}"
    l_run_ms="${l_run_info%%|*}"
    l_out="${l_run_info#*|}"

    if [[ "$k_out" != "$l_out" ]]; then
        echo "MISMATCH on $name: kova='$k_out' vs llvm='$l_out'" >&2
        exit 1
    fi

    printf "%-14s | %-12s | %-12s | %-10s | %-10s | %-10s | %-10s\n" \
        "$name" "$k_build_ms" "$l_build_ms" "${k_sz}B" "${l_sz}B" "$k_run_ms" "$l_run_ms"
done
echo "ALL 3 WORKLOADS BIT-EXACT (Kova == LLVM)!"
