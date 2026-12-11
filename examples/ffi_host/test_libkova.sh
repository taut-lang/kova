#!/usr/bin/env bash
set -euo pipefail

export PATH="/Users/lijie/.local/bin:$PATH"
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

echo "=== Building production libkova.dylib + include/kova.h + libkova.a (--no-runtime) ==="
mkdir -p "$ROOT/include" "$ROOT/bindings"

taut build "$ROOT/libkova/libkova.taut" \
    --lib shared --opt O2 \
    --emit-header "$ROOT/include/kova.h" \
    -o "$TMP/libkova.dylib"

# Verify strict symbol isolation on --lib shared (0 leaked _taut_* runtime symbols, >= 8 _kova_* exports!)
LEAKED_SHARED=$(nm -gU "$TMP/libkova.dylib" | grep -c " _taut_" || true)
EXPORTED_KOVA=$(nm -gU "$TMP/libkova.dylib" | grep -c " _kova_" || true)
if [ "$LEAKED_SHARED" -ne 0 ]; then
    echo "FAIL: libkova.dylib leaked $LEAKED_SHARED internal _taut_* symbols!"
    nm -gU "$TMP/libkova.dylib" | grep " _taut_"
    exit 1
fi
if [ "$EXPORTED_KOVA" -lt 8 ]; then
    echo "FAIL: expected >= 8 _kova_* exports in libkova.dylib, found $EXPORTED_KOVA"
    exit 1
fi
echo "libkova.dylib symbol isolation PASS: $EXPORTED_KOVA _kova_* exports, 0 leaked _taut_* symbols ($(wc -c < "$TMP/libkova.dylib" | tr -d ' ') bytes)"

# Verify --lib static --no-runtime omits taut_rt_*.o!
taut build "$ROOT/libkova/libkova.taut" \
    --lib static --no-runtime --opt O2 \
    -o "$TMP/libkova_nort.a"
LEAKED_NORT=$(nm -gU "$TMP/libkova_nort.a" | grep -c " _taut_rc_" || true)
if [ "$LEAKED_NORT" -ne 0 ]; then
    echo "FAIL: libkova_nort.a still bundled _taut_rc_* symbols!"
    exit 1
fi
echo "libkova.a (--no-runtime) PASS: $(wc -c < "$TMP/libkova_nort.a" | tr -d ' ') bytes, 0 bundled _taut_rc_* symbols"

# 1. Compile & run C host linking against libkova.dylib + generated include/kova.h!
cc -O2 -I"$ROOT/include" "$ROOT/examples/ffi_host/host_c.c" \
    -L"$TMP" -lkova -Wl,-rpath,"$TMP" \
    -o "$TMP/host_c"
"$TMP/host_c" "$TMP/out_c.o" "$TMP/out_c_bin"

# Verify emitted Mach-O + DWARF v5 `.o` via Apple llvm-dwarfdump AND emitted signed exe!
xcrun llvm-dwarfdump --verify "$TMP/out_c.o" >/dev/null
echo "C host emitted DWARF v5 Mach-O .o PASS (llvm-dwarfdump --verify: 0 errors)"
chmod +x "$TMP/out_c_bin"
codesign --verify -v "$TMP/out_c_bin" 2>&1
EXE_OUT=$("$TMP/out_c_bin")
echo "$EXE_OUT" | grep -q "42"
echo "C host emitted zero-cc macOS exe PASS: $EXE_OUT"

# 2. Compile & run Rust host linking against libkova.dylib!
rustc -O "$ROOT/examples/ffi_host/host_rs.rs" \
    -L native="$TMP" -l dylib=kova -C link-arg=-Wl,-rpath,"$TMP" \
    -o "$TMP/host_rs"
"$TMP/host_rs" "$TMP/out_rs.wasm"
if command -v wasmtime >/dev/null 2>&1; then
    WRES=$(wasmtime --invoke compute "$TMP/out_rs.wasm" 6 9)
    [ "$WRES" = "61" ]
    echo "Rust host emitted Wasm32 verified via wasmtime PASS: compute(6,9) = $WRES"
fi

# Clean up any stale binary artifacts under bindings/ (keep source bindings only)
rm -f "$ROOT/bindings/liblibkova.a"

echo "=== ALL LIBKOVA PRODUCTION C-ABI TESTS PASSED ==="
