#!/usr/bin/env bash
set -euo pipefail

export PATH="$PATH:$HOME/.local/bin"
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

echo "=== Building production libkova.dylib + include/kova.h + libkova.a (--no-runtime) ==="
mkdir -p "$ROOT/include" "$ROOT/bindings"

if [ -n "${KOVA_PREBUILT_DYLIB:-}" ] && [ -f "$KOVA_PREBUILT_DYLIB" ]; then
    echo "Reusing prebuilt libkova.dylib from $KOVA_PREBUILT_DYLIB"
    cp "$KOVA_PREBUILT_DYLIB" "$TMP/libkova.dylib"
else
    taut build "$ROOT/libkova/libkova.taut" \
        --lib shared --opt O3 \
        --emit-header "$ROOT/include/kova.h" \
        -o "$TMP/libkova.dylib"
fi

# Verify strict symbol isolation on --lib shared (0 leaked _taut_* runtime symbols, >= 8 _kova_* exports, 0 trace overhead!)
LEAKED_SHARED=$(nm -gU "$TMP/libkova.dylib" | grep -c " _taut_" || true)
EXPORTED_KOVA=$(nm -gU "$TMP/libkova.dylib" | grep -c " _kova_" || true)
TRACE_PUSH=$(nm "$TMP/libkova.dylib" | grep -c "taut_trace_push" || true)
TRACE_POP=$(nm "$TMP/libkova.dylib" | grep -c "taut_trace_pop" || true)
if [ "$LEAKED_SHARED" -ne 0 ]; then
    echo "FAIL: libkova.dylib leaked $LEAKED_SHARED internal _taut_* symbols!"
    nm -gU "$TMP/libkova.dylib" | grep " _taut_"
    exit 1
fi
if [ "$EXPORTED_KOVA" -lt 8 ]; then
    echo "FAIL: expected >= 8 _kova_* exports in libkova.dylib, found $EXPORTED_KOVA"
    exit 1
fi
if [ "$TRACE_PUSH" -ne 0 ] || [ "$TRACE_POP" -ne 0 ]; then
    echo "FAIL: production --opt O3 libkova.dylib still contains taut_trace_push($TRACE_PUSH) / taut_trace_pop($TRACE_POP)!"
    exit 1
fi
echo "libkova.dylib symbol isolation PASS: $EXPORTED_KOVA _kova_* exports, 0 leaked _taut_* symbols, 0 trace hooks ($(wc -c < "$TMP/libkova.dylib" | tr -d ' ') bytes)"

# Verify --lib static --no-runtime omits taut_rt_*.o and taut_trace_push/pop!
if [ -n "${KOVA_PREBUILT_STATIC_NORT:-}" ] && [ -f "$KOVA_PREBUILT_STATIC_NORT" ]; then
    echo "Reusing prebuilt libkova_nort.a from $KOVA_PREBUILT_STATIC_NORT"
    cp "$KOVA_PREBUILT_STATIC_NORT" "$TMP/libkova_nort.a"
else
    taut build "$ROOT/libkova/libkova.taut" \
        --lib static --no-runtime --opt O3 \
        -o "$TMP/libkova_nort.a"
fi
LEAKED_NORT=$(nm -gU "$TMP/libkova_nort.a" | grep -c " _taut_rc_" || true)
TRACE_NORT=$(nm "$TMP/libkova_nort.a" | grep -c "taut_trace_push" || true)
if [ "$LEAKED_NORT" -ne 0 ]; then
    echo "FAIL: libkova_nort.a still bundled _taut_rc_* symbols!"
    exit 1
fi
if [ "$TRACE_NORT" -ne 0 ]; then
    echo "FAIL: libkova_nort.a still references taut_trace_push ($TRACE_NORT)!"
    exit 1
fi
echo "libkova.a (--no-runtime --opt O3) PASS: $(wc -c < "$TMP/libkova_nort.a" | tr -d ' ') bytes, 0 bundled _taut_rc_* symbols, 0 trace hooks"

# 1. Compile & run C host linking against libkova.dylib + generated include/kova.h!
cc -O2 -pthread -I"$ROOT/include" "$ROOT/examples/ffi_host/host_c.c" \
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

# 2. Native C-linked Wave 4 verification: returns_twice (setjmp/longjmp at -O0/-O2/-O3),
#    multi-object weak DataBlob deduplication, and native atomic_xchg/and/or execution!
cat > "$TMP/w4_sjlj.kir" <<'EOF'
module "w4_sjlj"
extern returns_twice fn @setjmp(ptr<as0>) -> (i32) cc(c)
extern fn @c_trigger_longjmp(ptr<as0>) -> () cc(c)
fn @kova_sjlj_test(i64) -> (i64) cc(c) {
entry(i64 %init):
    %env = stack_slot.ptr<as0> 256, align 16
    %loc = stack_slot.ptr<as0> 8, align 8
    store %loc, %init, align 8
    %r = call.i32 @setjmp(%env)
    %z = const.i32 0
    %first = icmp.eq %r, %z
    br %first, do_jump(), after_jump()
do_jump():
    %c677 = const.i64 677
    %cur = load.i64 %loc, align 8
    %upd = add.wrap.i64 %cur, %c677
    store %loc, %upd, align 8
    call.void @c_trigger_longjmp(%env)
    %bad = const.i64 -1
    ret %bad
after_jump():
    %fin = load.i64 %loc, align 8
    ret %fin
}
EOF

cat > "$TMP/w4_weak_a.kir" <<'EOF'
module "w4_weak_a"
weak data.mut @kova_shared_weak_glob = "\x2a\x00\x00\x00\x00\x00\x00\x00", align 8
fn @weak_set_a(i64) -> (i64) cc(c) {
entry(i64 %v):
    %p = sym_addr.ptr<as0> @kova_shared_weak_glob
    %old = atomic_xchg.seq_cst.i64 %p, %v
    ret %old
}
EOF

cat > "$TMP/w4_weak_b.kir" <<'EOF'
module "w4_weak_b"
weak data.mut @kova_shared_weak_glob = "\x2a\x00\x00\x00\x00\x00\x00\x00", align 8
fn @weak_ops_b(i64, i64) -> (i64) cc(c) {
entry(i64 %or_bits, i64 %and_mask):
    %p = sym_addr.ptr<as0> @kova_shared_weak_glob
    %o1 = atomic_or.acq_rel.i64 %p, %or_bits
    %o2 = atomic_and.acq_rel.i64 %p, %and_mask
    %fin = atomic_load.seq_cst.i64 %p
    %s = add.wrap.i64 %o1, %o2
    %res = add.wrap.i64 %s, %fin
    ret %res
}
EOF

cat > "$TMP/w4_native_driver.c" <<'EOF'
#include <assert.h>
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>

void c_trigger_longjmp(void* env) {
    longjmp(*(jmp_buf*)env, 1);
}

extern int64_t kova_sjlj_test(int64_t init);
extern int64_t weak_set_a(int64_t v);
extern int64_t weak_ops_b(int64_t or_bits, int64_t and_mask);

int main(void) {
    // 1. setjmp/longjmp returns_twice test: 100 + 677 = 777 MUST survive longjmp!
    assert(kova_sjlj_test(100) == 777);
    assert(kova_sjlj_test(1000) == 1677);

    // 2. Multi-object weak DataBlob dedup + atomic_xchg/atomic_or/atomic_and!
    // Initial value is 42; weak_set_a exchanges to 0x105 and returns old 42.
    assert(weak_set_a(0x105) == 42);
    // weak_ops_b reads the SAME coalesced global:
    //   atomic_or(0x10) -> old=0x105, new=0x115
    //   atomic_and(0xff) -> old=0x115, new=0x15
    //   atomic_load -> 0x15; sum = 0x105 + 0x115 + 0x15 = 559
    assert(weak_ops_b(0x10, 0xff) == (0x105 + 0x115 + 0x15));
    printf("Wave 4 native driver PASS (setjmp/longjmp + multi-obj weak dedup + atomic_xchg/or/and)\n");
    return 0;
}
EOF

# Build helper CLI binary using libkova to test -O0, -O2, -O3 sjlj + weak dedup!
cat > "$TMP/compile_o.c" <<'EOF'
#include <stdio.h>
#include <stdlib.h>
#include "kova.h"
int main(int argc, char** argv) {
    if (argc < 5) return 2;
    int64_t r = kova_compile_file((const uint8_t*)argv[1], atoll(argv[2]), atoll(argv[3]), (const uint8_t*)argv[4]);
    return (r > 0) ? 0 : 1;
}
EOF
cc -O2 -I"$ROOT/include" "$TMP/compile_o.c" -L"$TMP" -lkova -Wl,-rpath,"$TMP" -o "$TMP/compile_o"
"$TMP/compile_o" "$TMP/w4_weak_a.kir" 1 2 "$TMP/w4_weak_a.o"
"$TMP/compile_o" "$TMP/w4_weak_b.kir" 1 2 "$TMP/w4_weak_b.o"
for OPT_LVL in 0 2 4; do
    "$TMP/compile_o" "$TMP/w4_sjlj.kir" 1 "$OPT_LVL" "$TMP/w4_sjlj_O${OPT_LVL}.o"
    cc -O2 "$TMP/w4_native_driver.c" "$TMP/w4_sjlj_O${OPT_LVL}.o" "$TMP/w4_weak_a.o" "$TMP/w4_weak_b.o" -o "$TMP/w4_drv_O${OPT_LVL}"
    "$TMP/w4_drv_O${OPT_LVL}"
done

# 3. Compile & run Rust host linking against libkova.dylib!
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
