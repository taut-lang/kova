#!/usr/bin/env bash
set -euo pipefail

TAUT="${TAUT:-/Users/lijie/.local/bin/taut}"
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

echo "=== Using Taut: $("$TAUT" --version) ($TAUT) ==="

echo ""
echo ">>> [Spike 1] 1M Flat SoA/AoS Arena + L0 Bounds Elision + Linear IR Gate"
"$TAUT" check "$SCRIPT_DIR/spike1_flat_arena/spike1_flat_arena.taut" --profile-proofs
"$TAUT" test --backend aot "$SCRIPT_DIR/spike1_flat_arena/spike1_flat_arena.taut"
"$TAUT" build "$SCRIPT_DIR/spike1_flat_arena/spike1_flat_arena.taut" --opt O3 -o "$TMP/spike1"
"$TMP/spike1"

echo ""
echo ">>> [Spike 2] Multi-Threaded Parallel Function Arena (8M insts, 1/2/4/8 threads)"
"$TAUT" check "$SCRIPT_DIR/spike2_parallel_compile/spike2_parallel_compile.taut" >/dev/null
"$TAUT" test --backend aot "$SCRIPT_DIR/spike2_parallel_compile/spike2_parallel_compile.taut"
"$TAUT" build "$SCRIPT_DIR/spike2_parallel_compile/spike2_parallel_compile.taut" --opt O3 -o "$TMP/spike2"
"$TMP/spike2"

echo ""
echo ">>> [Spike 3] C-ABI Static/Shared Library Export & Runtime Symbol Isolation (PR #164)"
"$TAUT" build "$SCRIPT_DIR/spike3_cabi_export/libkova_probe.taut" \
    --lib static --opt O3 \
    --emit-header "$TMP/kova_probe.h" \
    --emit-rust "$TMP/kova_probe.rs" \
    -o "$TMP/libkova_probe.a"
cc -O2 -I"$TMP" "$SCRIPT_DIR/spike3_cabi_export/host_c.c" "$TMP/libkova_probe.a" -o "$TMP/host_c"
"$TMP/host_c"
rustc -O "$SCRIPT_DIR/spike3_cabi_export/host_rs.rs" -L native="$TMP" -l static=kova_probe -o "$TMP/host_rs"
"$TMP/host_rs"

# Verify PR #164: --lib shared hides internal taut_* runtime symbols
"$TAUT" build "$SCRIPT_DIR/spike3_cabi_export/libkova_probe.taut" \
    --lib shared --opt O3 -o "$TMP/libkova_probe.dylib"
LEAKED_SHARED=$(nm -gU "$TMP/libkova_probe.dylib" | grep -c " _taut_" || true)
if [ "$LEAKED_SHARED" -ne 0 ]; then
    echo "FAIL: --lib shared leaked $LEAKED_SHARED internal taut_* symbols!"
    exit 1
fi
echo "Spike 3 [--lib shared symbol isolation]: PASS (0 leaked _taut_* symbols)"

# Verify PR #164: --lib static --no-runtime omits taut_rt_*.o
"$TAUT" build "$SCRIPT_DIR/spike3_cabi_export/libkova_probe.taut" \
    --lib static --no-runtime --opt O3 -o "$TMP/libkova_probe_nort.a"
LEAKED_NORT=$(nm -gU "$TMP/libkova_probe_nort.a" | grep -c " _taut_rc_" || true)
if [ "$LEAKED_NORT" -ne 0 ]; then
    echo "FAIL: --lib static --no-runtime still bundled _taut_rc_* symbols!"
    exit 1
fi
echo "Spike 3 [--lib static --no-runtime]: PASS (0 bundled _taut_rc_* symbols)"

echo ""
echo ">>> [Spike 4] Apple Silicon MAP_JIT AArch64 Emission & Execution"
"$TAUT" check "$SCRIPT_DIR/spike4_map_jit/spike4_map_jit.taut" >/dev/null
"$TAUT" build "$SCRIPT_DIR/spike4_map_jit/spike4_map_jit.taut" --opt O3 -o "$TMP/spike4"
"$TMP/spike4"

echo ""
echo "=== ALL 4 PHASE 0.5 HOST READINESS SPIKES PASSED ==="
