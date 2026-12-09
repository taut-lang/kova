#!/usr/bin/env bash
set -euo pipefail

TAUT="${TAUT:-/Users/lijie/source/cpunion/tenon-lang/target/release/taut}"
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

echo "=== Using Taut: $("$TAUT" --version) ($TAUT) ==="

echo ""
echo ">>> [Spike 1] 1M Flat SoA/AoS Arena + L0 Bounds Elision + Linear IR Gate"
"$TAUT" check "$SCRIPT_DIR/spike1_flat_arena.taut" --profile-proofs
"$TAUT" test --backend aot "$SCRIPT_DIR/spike1_flat_arena.taut"
"$TAUT" build "$SCRIPT_DIR/spike1_flat_arena.taut" --opt O3 -o "$TMP/spike1"
"$TMP/spike1"

echo ""
echo ">>> [Spike 2] Multi-Threaded Parallel Function Arena (8M insts, 1/2/4/8 threads)"
"$TAUT" check "$SCRIPT_DIR/spike2_parallel_compile.taut" >/dev/null
"$TAUT" test --backend aot "$SCRIPT_DIR/spike2_parallel_compile.taut"
"$TAUT" build "$SCRIPT_DIR/spike2_parallel_compile.taut" --opt O3 -o "$TMP/spike2"
"$TMP/spike2"

echo ""
echo ">>> [Spike 3] C-ABI Static Library Export -> Independent C & Rust Hosts"
"$TAUT" build "$SCRIPT_DIR/spike3_cabi_export/libkova_probe.taut" \
    --lib static --opt O3 \
    --emit-header "$TMP/kova_probe.h" \
    --emit-rust "$TMP/kova_probe.rs" \
    -o "$TMP/libkova_probe.a"
cc -O2 -I"$TMP" "$SCRIPT_DIR/spike3_cabi_export/host_c.c" "$TMP/libkova_probe.a" -o "$TMP/host_c"
"$TMP/host_c"
rustc -O "$SCRIPT_DIR/spike3_cabi_export/host_rs.rs" -L native="$TMP" -l static=kova_probe -o "$TMP/host_rs"
"$TMP/host_rs"

echo ""
echo ">>> [Spike 4] Apple Silicon MAP_JIT AArch64 Emission & Execution"
"$TAUT" check "$SCRIPT_DIR/spike4_map_jit/spike4_map_jit.taut" >/dev/null
"$TAUT" build "$SCRIPT_DIR/spike4_map_jit/spike4_map_jit.taut" --opt O3 -o "$TMP/spike4"
"$TMP/spike4"

echo ""
echo "=== ALL 4 PHASE 0.5 HOST READINESS SPIKES PASSED ==="
