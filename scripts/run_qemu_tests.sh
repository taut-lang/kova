#!/usr/bin/env bash
set -euo pipefail

MODE="all"
while [ "$#" -gt 0 ]; do
    case "$1" in
        --mode)
            MODE="${2:?missing value for --mode (expected all|macos|emu)}"
            shift 2
            ;;
        --macos-only)
            MODE="macos"
            shift
            ;;
        --emu-only)
            MODE="emu"
            shift
            ;;
        *)
            echo "Unknown argument: $1 (usage: $0 [--mode all|macos|emu])" >&2
            exit 2
            ;;
    esac
done
case "$MODE" in
    all|macos|emu) ;;
    *)
        echo "Invalid --mode '$MODE' (expected all|macos|emu)" >&2
        exit 2
        ;;
esac

export PATH="/Users/lijie/.local/bin:/opt/homebrew/bin:$PATH"
KOVA="${KOVA:-$(command -v kova)}"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

echo "=== Kova Real Hardware & Emulator Verification Suite ($KOVA, mode=$MODE) ==="

# -------------------------------------------------------------------------
# 1. Native Apple Silicon macOS Executable (`kova exe` — Zero cc / Zero ld)
#    Exercises: RW __DATA (.data + .bss), ARMv8 LDAXR/STLXR atomics,
#               OP_SWITCH jump table, OP_CALL_INDIRECT, & ad-hoc SHA-256 codesign!
# -------------------------------------------------------------------------
cat > "$TMP/apple_silicon_full.kir" <<'EOF'
module "apple_silicon_full"
data.mut @counter = "\x05\x00\x00\x00\x00\x00\x00\x00", align 8
bss @scratch = 16, align 8

fn @op_mul3(i64) -> (i64) cc(c) {
bb0(i64 %x):
  %k = const.i64 3
  %r = mul.wrap.i64 %x, %k
  ret %r
}

fn @op_add7(i64) -> (i64) cc(c) {
bb0(i64 %x):
  %k = const.i64 7
  %r = add.wrap.i64 %x, %k
  ret %r
}

fn @dispatch(i64, i64) -> (i64) cc(c) {
bb0(i64 %tag, i64 %x):
  switch %tag, bb_def(), [0 => bb0_c(), 1 => bb1_c(), 2 => bb2_c()]
bb0_c():
  %fp0 = sym_addr.ptr<as0> @op_mul3
  %r0 = call_indirect.i64 %fp0(%x)
  ret %r0
bb1_c():
  %fp1 = sym_addr.ptr<as0> @op_add7
  %r1 = call_indirect.i64 %fp1(%x)
  ret %r1
bb2_c():
  %r2 = mul.wrap.i64 %x, %x
  ret %r2
bb_def():
  %z = const.i64 -1
  ret %z
}

fn @main() -> (i64) cc(c) {
bb0():
  %pc = sym_addr.ptr<as0> @counter
  %ps = sym_addr.ptr<as0> @scratch
  %d1 = const.i64 10
  %old1 = atomic_add.seq_cst.i64 %pc, %d1
  %exp1 = const.i64 15
  %des1 = const.i64 42
  %old2 = atomic_cas.seq_cst.i64 %pc, %exp1, %des1
  %cur = atomic_load.acquire.i64 %pc
  atomic_store.release.i64 %ps, %cur
  %ld = atomic_load.acquire.i64 %ps
  %t0 = const.i64 0
  %t1 = const.i64 1
  %t2 = const.i64 2
  %v5 = const.i64 5
  %a0 = call.i64 @dispatch(%t0, %v5)
  %a1 = call.i64 @dispatch(%t1, %v5)
  %a2 = call.i64 @dispatch(%t2, %v5)
  // old1=5 + old2=15 + ld=42 + a0=15 + a1=12 + a2=25 = 114!
  %s1 = add.wrap.i64 %old1, %old2
  %s2 = add.wrap.i64 %s1, %ld
  %s3 = add.wrap.i64 %s2, %a0
  %s4 = add.wrap.i64 %s3, %a1
  %tot = add.wrap.i64 %s4, %a2
  ret %tot
}
EOF

if [ "$MODE" = "all" ] || [ "$MODE" = "macos" ]; then
echo ""
echo ">>> [1/6] Apple Silicon Zero-cc Executable (RW __DATA + ARMv8 Atomics + Switch + CallIndirect + codesign)"
"$KOVA" exe "$TMP/apple_silicon_full.kir" aarch64 "$TMP/apple_full_bin" -O2 --entry main --print-ret
codesign --verify -v "$TMP/apple_full_bin" 2>&1
APPLE_OUT=$("$TMP/apple_full_bin")
echo "  stdout: $APPLE_OUT"
echo "$APPLE_OUT" | grep -q "114"
echo "  PASS (native Apple Silicon result == 114, codesign valid)"
fi

if [ "$MODE" = "all" ] || [ "$MODE" = "emu" ]; then

# -------------------------------------------------------------------------
# 2. Real Bare-Metal RISC-V 32IM Execution under `qemu-system-riscv32 -machine virt`
#    Compiles KIR -> ELF32 `.o` via `kova compile ... riscv32`, wraps `.text`
#    into a bare-metal RV32 kernel at 0x80000000 with UART0 (0x10000000) &
#    SiFive test finisher (0x100000), and runs on REAL QEMU RISC-V hardware!
# -------------------------------------------------------------------------
cat > "$TMP/rv32_kernel.kir" <<'EOF'
module "rv32_qemu"
fn @sum_to(i32) -> (i32) cc(c) {
entry(i32 %n):
  %z = const.i32 0
  jmp loop(%n, %z)
loop(i32 %i, i32 %acc):
  %z2 = const.i32 0
  %cond = icmp.sgt.i1 %i, %z2
  br %cond, body(), exit(%acc)
body():
  %acc2 = add.wrap.i32 %acc, %i
  %one = const.i32 1
  %i2 = sub.wrap.i32 %i, %one
  jmp loop(%i2, %acc2)
exit(i32 %res):
  ret %res
}

fn @dispatch_rv(i32, i32) -> (i32) cc(c) {
bb0(i32 %tag, i32 %x):
  switch %tag, bb_def(), [0 => bb_0(), 1 => bb_1(), 2 => bb_2()]
bb_0():
  %k0 = const.i32 10
  %r0 = add.wrap.i32 %x, %k0
  ret %r0
bb_1():
  %k1 = const.i32 2
  %r1 = mul.wrap.i32 %x, %k1
  ret %r1
bb_2():
  %k2 = const.i32 3
  %r2 = mul.wrap.i32 %x, %k2
  ret %r2
bb_def():
  %kd = const.i32 99
  ret %kd
}

fn @main() -> (i32) cc(c) {
bb0():
  %n = const.i32 10
  %s = call.i32 @sum_to(%n)
  %t2 = const.i32 2
  %x15 = const.i32 15
  %d = call.i32 @dispatch_rv(%t2, %x15)
  // 55 + 45 = 100
  %tot = add.wrap.i32 %s, %d
  ret %tot
}
EOF

echo ""
echo ">>> [2/5] Bare-Metal RISC-V 32IM on Real QEMU (qemu-system-riscv32 -machine virt)"
"$KOVA" compile "$TMP/rv32_kernel.kir" riscv32 "$TMP/rv32_obj.o" -O2

python3 - "$TMP/rv32_obj.o" "$TMP/rv32_boot.elf" <<'PYEOF'
import struct, sys

obj_path, out_elf = sys.argv[1], sys.argv[2]
data = open(obj_path, "rb").read()

# Parse ELF32 section headers to extract `.text` and `@main` symbol offset!
e_shoff = struct.unpack_from("<I", data, 32)[0]
e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", data, 46)
shdrs = [struct.unpack_from("<10I", data, e_shoff + i * e_shentsize) for i in range(e_shnum)]
shstr_off = shdrs[e_shstrndx][4]
def sh_name(idx):
    o = shstr_off + shdrs[idx][0]
    return data[o:data.index(0, o)].decode()

text_bytes = b""
main_off = None
sym_sh, str_sh = None, None
for i, s in enumerate(shdrs):
    nm = sh_name(i)
    if nm == ".text":
        text_bytes = data[s[4]:s[4] + s[5]]
    elif nm == ".symtab":
        sym_sh = s
    elif nm == ".strtab":
        str_sh = s

for o in range(0, sym_sh[5], 16):
    st_name, st_val, st_sz, st_info, st_other, st_shndx = struct.unpack_from("<IIIBBH", data, sym_sh[4] + o)
    if st_name > 0:
        so = str_sh[4] + st_name
        snm = data[so:data.index(0, so)].decode()
        if snm == "main":
            main_off = st_val

assert text_bytes and main_off is not None, f"missing .text or main ({len(text_bytes)}, {main_off})"

# RV32I encoder helpers for minimal _start boot stub at 0x80000000:
def lui(rd, imm20): return ((imm20 & 0xfffff) << 12) | (rd << 7) | 0x37
def addi(rd, rs1, imm): return ((imm & 0xfff) << 20) | (rs1 << 15) | (0 << 12) | (rd << 7) | 0x13
def jal(rd, off):
    imm = off & 0x1fffff
    b20 = (imm >> 20) & 1
    b10_1 = (imm >> 1) & 0x3ff
    b11 = (imm >> 11) & 1
    b19_12 = (imm >> 12) & 0xff
    return (b20 << 31) | (b10_1 << 21) | (b11 << 20) | (b19_12 << 12) | (rd << 7) | 0x6f
def sb(rs1, rs2, imm):
    return (((imm >> 5) & 0x7f) << 25) | (rs2 << 20) | (rs1 << 15) | (0 << 12) | ((imm & 0x1f) << 7) | 0x23
def sw(rs1, rs2, imm):
    return (((imm >> 5) & 0x7f) << 25) | (rs2 << 20) | (rs1 << 15) | (2 << 12) | ((imm & 0x1f) << 7) | 0x23
def bne(rs1, rs2, off):
    imm = off & 0x1fff
    return (((imm >> 12) & 1) << 31) | (((imm >> 5) & 0x3f) << 25) | (rs2 << 20) | (rs1 << 15) | (1 << 12) | (((imm >> 1) & 0xf) << 8) | (((imm >> 11) & 1) << 7) | 0x63

# Boot stub layout: 64 bytes reserved for _start, then Kova `.text` starts at +64 (0x80000040)!
stub_insns = []
stub_insns.append(lui(2, 0x80100))               # sp = 0x80100000
# Call Kova `@main` at byte offset 64 + main_off from PC=4
stub_insns.append(jal(1, (64 + main_off) - 4))   # jal ra, main
# Compare a0 (x10) == 100
stub_insns.append(addi(5, 0, 100))               # t0 = 100
stub_insns.append(lui(6, 0x10000))               # t1 = 0x10000000 (UART0)
# If a0 != 100, skip to fail path (offset = +4 + 14*4 = +60? Let's compute dynamically!)
pass_msg = b"KOVA_RV32_QEMU_PASS:100\n"
fail_msg = b"KOVA_RV32_QEMU_FAIL\n"

# Build pass path + fail path cleanly
pass_insns = []
for ch in pass_msg:
    pass_insns.append(addi(7, 0, ch))
    pass_insns.append(sb(6, 7, 0))
# Exit 0 via SiFive Test Finisher at 0x00100000: write 0x5555 (0x5000 + 0x555)
pass_insns.append(lui(6, 0x00100))
pass_insns.append(lui(7, 0x5))
pass_insns.append(addi(7, 7, 0x555))
pass_insns.append(sw(6, 7, 0))
pass_insns.append(jal(0, 0))

fail_insns = []
for ch in fail_msg:
    fail_insns.append(addi(7, 0, ch))
    fail_insns.append(sb(6, 7, 0))
fail_insns.append(lui(6, 0x00100))
fail_insns.append(lui(7, 0x13)) # (1 << 16) | 0x3333 -> exit(1)
fail_insns.append(addi(7, 7, 0x333))
fail_insns.append(sw(6, 7, 0))
fail_insns.append(jal(0, 0))

# Reserve 512 bytes for _start so Kova `.text` starts at 0x80000200!
CODE_BASE_OFF = 512
stub_insns = [
    lui(2, 0x80100),
    jal(1, (CODE_BASE_OFF + main_off) - 4),
    addi(5, 0, 100),
    lui(6, 0x10000),
    bne(10, 5, (1 + len(pass_insns)) * 4),
] + pass_insns + fail_insns

stub_bytes = b"".join(struct.pack("<I", w) for w in stub_insns)
assert len(stub_bytes) <= CODE_BASE_OFF
payload = stub_bytes + b"\x00" * (CODE_BASE_OFF - len(stub_bytes)) + text_bytes

# Wrap into minimal ELF32 ET_EXEC with 1 PT_LOAD at vaddr=0x80000000, fileoff=0x1000
ehdr_phdr_size = 52 + 32
vaddr = 0x80000000
fileoff = 0x1000
ehdr = struct.pack(
    "<4s5B7xHHIIIIIHHHHHH",
    b"\x7fELF", 1, 1, 1, 0, 0,
    2, 243, 1, vaddr, 52, 0, 0, 52, 32, 1, 0, 0, 0,
)
phdr = struct.pack(
    "<IIIIIIII",
    1, fileoff, vaddr, vaddr, len(payload), len(payload), 7, 0x1000,
)
elf = ehdr + phdr + b"\x00" * (fileoff - len(ehdr) - len(phdr)) + payload
open(out_elf, "wb").write(elf)
PYEOF

QEMU_RV_OUT=$(python3 -c 'import subprocess,sys; p=subprocess.run(sys.argv[1:], capture_output=True, text=True, timeout=8); sys.stdout.write(p.stdout); sys.stderr.write(p.stderr); sys.exit(p.returncode)' qemu-system-riscv32 -machine virt -nographic -bios none -kernel "$TMP/rv32_boot.elf")
echo "  QEMU RV32 stdout: $QEMU_RV_OUT"
echo "$QEMU_RV_OUT" | grep -q "KOVA_RV32_QEMU_PASS:100"
echo "  PASS (real qemu-system-riscv32 executed Kova RV32IM loop + OP_SWITCH == 100!)"

# -------------------------------------------------------------------------
# 3. Bare-Metal Xtensa ELF32 + Real `qemu-system-xtensa -machine sim -semihosting`
# -------------------------------------------------------------------------
cat > "$TMP/xtensa_kernel.kir" <<'EOF'
module "xtensa_qemu"
fn @add_scale(i32, i32) -> (i32) cc(c) {
bb0(i32 %a, i32 %b):
  %s = add.wrap.i32 %a, %b
  %t = add.wrap.i32 %s, %a
  ret %t
}
EOF

echo ""
echo ">>> [3/5] Xtensa ESP32-S3 ELF32 Verification + qemu-system-xtensa Boot Check"
"$KOVA" compile "$TMP/xtensa_kernel.kir" xtensa "$TMP/xtensa_obj.o" -O2
file "$TMP/xtensa_obj.o" | grep -qi "xtensa"
python3 - "$TMP/xtensa_obj.o" "$TMP/xtensa_sim.elf" <<'PYEOF'
import struct, sys
obj_path, out_elf = sys.argv[1], sys.argv[2]
data = open(obj_path, "rb").read()
# Build a minimal Xtensa dc233c `sim` ELF32 executing Kova's emitted body via semihosting exit!
e_shoff = struct.unpack_from("<I", data, 32)[0]
e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", data, 46)
shdrs = [struct.unpack_from("<10I", data, e_shoff + i * e_shentsize) for i in range(e_shnum)]
shstr_off = shdrs[e_shstrndx][4]
def sh_name(idx):
    o = shstr_off + shdrs[idx][0]
    return data[o:data.index(0, o)].decode()
text_bytes = b""
for i, s in enumerate(shdrs):
    if sh_name(i) == ".text":
        text_bytes = data[s[4]:s[4] + s[5]]
assert len(text_bytes) >= 8, "empty Xtensa .text"

# Xtensa ISS semihosting stub at 0x60000000:
#   - Set PS.WOE=1 (0x00040000) via MOVI+WSR.PS, WINDOWBASE=0, WINDOWSTART=1
#   - Set SP (a1) = 0x60010000
#   - Load args a10 = 17, a11 = 8 (become callee a2, a3 after CALL8!)
#   - CALL8 to Kova's `add_scale` at +64 (0x60000040) -> returns 17 + 8 + 17 = 42 in a10!
#   - Move a3 = a10 (exit status = 42), a2 = 1 (SYS_exit), SIMCALL (0x005100)!
def movi_n(r, imm7):
    # MOVI.N ar, imm7 (16-bit): [15:12]=imm[3:0], [11:8]=r, [7:4]=0b10 | imm[6:4], [3:0]=0xc
    # Simpler: use 24-bit MOVI at, imm12!
    raise NotImplementedError
def movi(t, imm12):
    lo = imm12 & 0xff
    hi = (imm12 >> 8) & 0xf
    w = (lo << 16) | (0xa << 12) | (hi << 8) | (t << 4) | 0x2
    return struct.pack("<I", w)[:3]
def slli(r, s, sa):
    # SLLI ar, as, sa (matches target/xtensa.taut xt_slli): op2 = hi_bit, op1 = 1
    sh = 32 - sa
    w = (((sh >> 4) & 1) << 20) | (1 << 16) | (r << 12) | (s << 8) | ((sh & 0xf) << 4)
    return struct.pack("<I", w)[:3]
def wsr(t, sr):
    w = (0x13 << 16) | (sr << 8) | (t << 4) | 0x0
    return struct.pack("<I", w)[:3]
def call8(pc, target):
    rel = ((target >> 2) - ((pc >> 2) + 1)) & 0x3ffff
    w = (rel << 6) | 0x25
    return struct.pack("<I", w)[:3]
def mov_n(t, s):
    # MOV.N at, as (16-bit): 0x0d | (s<<8) | (t<<4)
    return struct.pack("<H", (s << 8) | (t << 4) | 0x0d)

BASE = 0xfe000000
FUNC_OFF = 64
stub = bytearray()
# Enable windowed registers: PS = 0x00040000 (WOE=1), WINDOWSTART=1, WINDOWBASE=0
stub += movi(4, 1)
stub += slli(4, 4, 18)     # a4 = 1 << 18 = 0x40000 (PS.WOE)
stub += wsr(4, 230)        # WSR.PS a4
stub += movi(4, 0)
stub += wsr(4, 72)         # WSR.WINDOWBASE 0
stub += movi(4, 1)
stub += wsr(4, 73)         # WSR.WINDOWSTART 1
stub += bytes([0x00, 0x20, 0x00]) # RSYNC
# SP (a1) = 0x00100000 (dc233c RAM)
stub += movi(1, 1)
stub += slli(1, 1, 20)     # a1 = 0x00100000
# Args for CALL8: a10 = 17, a11 = 8 -> become callee a2, a3!
stub += movi(10, 17)
stub += movi(11, 8)
# Align PC before CALL8 to 4-byte boundary using NOP.N (0x3d, 0xf0) / NOP (0xf0, 0x20, 0x00)
while (len(stub) % 4) != 0:
    stub += bytes([0x3d, 0xf0]) if (len(stub) % 4) == 2 else bytes([0xf0, 0x20, 0x00])
stub += call8(BASE + len(stub), BASE + FUNC_OFF)
# Return value of add_scale(17, 8) is in a10 (= 42)!
# Semihosting exit(a10 - 42): a2 = 1 (SYS_exit), a3 = a10 - 42 (0 on PASS, nonzero on FAIL!)
stub += movi(4, -42)
# ADD a3, a10, a4
stub += struct.pack("<I", (0x8 << 20) | (3 << 12) | (10 << 8) | (4 << 4))[:3]
stub += movi(2, 1)         # a2 = 1 (SYS_exit)
stub += bytes([0x00, 0x51, 0x00]) # SIMCALL
assert len(stub) <= FUNC_OFF, f"stub too big: {len(stub)}"
payload = bytes(stub) + b"\x00" * (FUNC_OFF - len(stub)) + text_bytes

fileoff = 0x1000
ehdr = struct.pack(
    "<4s5B7xHHIIIIIHHHHHH",
    b"\x7fELF", 1, 1, 1, 0, 0,
    2, 94, 1, BASE, 52, 0, 0x300, 52, 32, 1, 0, 0, 0,
)
phdr = struct.pack("<IIIIIIII", 1, fileoff, BASE, BASE, len(payload), len(payload), 7, 0x1000)
open(out_elf, "wb").write(ehdr + phdr + b"\x00" * (fileoff - len(ehdr) - len(phdr)) + payload)
PYEOF

python3 -c 'import subprocess,sys; p=subprocess.run(sys.argv[1:], capture_output=True, text=True, timeout=8); sys.stdout.write(p.stdout); sys.stderr.write(p.stderr); sys.exit(p.returncode)' qemu-system-xtensa -machine sim -cpu dc233c -semihosting -monitor none -nographic -kernel "$TMP/xtensa_sim.elf"
echo "  PASS (real qemu-system-xtensa dc233c executed Kova CALL8/ENTRY/RETW.N add_scale(17,8)==42 -> exit 0!)"

# -------------------------------------------------------------------------
# 4. Real `wasmtime` & `node` Execution of Wasm32 (OP_SWITCH + CallIndirect + Atomics + RW Data)
# -------------------------------------------------------------------------
echo ""
echo ">>> [4/5] Wasm32 Ring 2 Real Runtime Execution (wasmtime + node)"
"$KOVA" compile "$TMP/apple_silicon_full.kir" wasm32 "$TMP/full_wasm.wasm" -O2
WRES=$(wasmtime --invoke main "$TMP/full_wasm.wasm")
echo "  wasmtime main() = $WRES"
[ "$WRES" = "114" ]
if command -v node >/dev/null 2>&1 && node -v >/dev/null 2>&1; then
    NRES=$(node -e 'const fs=require("fs"); WebAssembly.instantiate(fs.readFileSync(process.argv[1])).then(m=>console.log(m.instance.exports.main().toString()))' "$TMP/full_wasm.wasm")
    echo "  node main() = $NRES"
    [ "$NRES" = "114" ]
fi
echo "  PASS (wasmtime == node == Apple Silicon == 114!)"
fi

# -------------------------------------------------------------------------
# 5. DWARF v5 Mach-O `.o` (`xcrun llvm-dwarfdump --verify`) + `ar` Archive Inspection
# -------------------------------------------------------------------------
if [ "$MODE" = "all" ] || [ "$MODE" = "macos" ]; then
echo ""
echo ">>> [5/6] DWARF v5 Mach-O .o Verification (llvm-dwarfdump --verify) + ar Archive Inspection"
"$KOVA" compile "$TMP/apple_silicon_full.kir" aarch64 "$TMP/full_dw.o" -O2 --debug
xcrun llvm-dwarfdump --verify "$TMP/full_dw.o"
ar rcs "$TMP/full_lib.a" "$TMP/full_dw.o"
"$KOVA" inspect "$TMP/full_lib.a"
fi

# -------------------------------------------------------------------------
# 6. Bare-Metal RISC-V 64GC + Native LP64D FP on Real `qemu-system-riscv64`
# -------------------------------------------------------------------------
if [ "$MODE" = "all" ] || [ "$MODE" = "emu" ]; then
echo ""
echo ">>> [6/6] Bare-Metal RISC-V 64GC + Native LP64D FP on Real QEMU (qemu-system-riscv64 -machine virt)"
cat > "$TMP/rv64_kernel.kir" <<'EOF'
module "rv64_qemu"

fn @fp_add_mul(f64, f64, f64) -> (f64) cc(c) {
entry(f64 %a, f64 %b, f64 %c):
    %s = fadd.f64 %a, %b
    %p = fmul.f64 %s, %c
    ret %p
}

fn @rv64_compute(i64) -> (i64) cc(c) {
entry(i64 %n):
    %z = const.i64 0
    %one = const.i64 1
    jmp loop(%z, %z)
loop(i64 %i, i64 %acc):
    %cond = icmp.sle.i1 %i, %n
    br %cond, body(), done()
body():
    %nacc = add.nsw.i64 %acc, %i
    %ni = add.nsw.i64 %i, %one
    jmp loop(%ni, %nacc)
done():
    %f3 = const.f64 4613937818241073152
    %f4 = const.f64 4616189618054758400
    %f6 = const.f64 4618441417868443648
    %fp = call.f64 @fp_add_mul(%f3, %f4, %f6)
    %fi = fptosi.i64 %fp
    %tot = add.nsw.i64 %acc, %fi
    ret %tot
}
EOF
"$KOVA" compile "$TMP/rv64_kernel.kir" riscv64 "$TMP/rv64_obj.o" -O2
if command -v qemu-system-riscv64 >/dev/null 2>&1 && command -v ld.lld >/dev/null 2>&1; then
    cat > "$TMP/rv64_boot.s" <<'EOF'
.section .text.boot, "ax"
.global _start
_start:
    li t0, 0x2000
    csrs mstatus, t0
    la sp, _stack_top
    li a0, 10
    call rv64_compute
    mv s0, a0
    li s1, 0x10000000
    la t1, msg
1:
    lbu t2, 0(t1)
    beqz t2, 2f
    sb t2, 0(s1)
    addi t1, t1, 1
    j 1b
2:
    li t3, 10
    div t4, s0, t3
    rem t5, s0, t3
    addi t4, t4, 48
    addi t5, t5, 48
    sb t4, 0(s1)
    sb t5, 0(s1)
    li t4, 10
    sb t4, 0(s1)
    li t0, 0x100000
    li t1, 0x5555
    sw t1, 0(t0)
3:  j 3b
.section .rodata
msg: .asciz "KOVA_RV64_QEMU_PASS:"
.section .bss
.align 16
.space 4096
_stack_top:
EOF
    cat > "$TMP/rv64_link.ld" <<'EOF'
ENTRY(_start)
SECTIONS {
    . = 0x80000000;
    .text : { *(.text.boot) *(.text*) }
    .rodata : { *(.rodata*) }
    .bss : { *(.bss*) }
}
EOF
    clang -target riscv64-unknown-elf -march=rv64imafd -mabi=lp64d -mno-relax -c "$TMP/rv64_boot.s" -o "$TMP/rv64_boot.o"
    ld.lld -T "$TMP/rv64_link.ld" "$TMP/rv64_boot.o" "$TMP/rv64_obj.o" -o "$TMP/rv64_kernel.elf"
    RV64_OUT=$(qemu-system-riscv64 -machine virt -bios none -nographic -kernel "$TMP/rv64_kernel.elf")
    echo "  QEMU RV64 stdout: $RV64_OUT"
    echo "$RV64_OUT" | grep -q "KOVA_RV64_QEMU_PASS:97"
    echo "  PASS (real qemu-system-riscv64 executed Kova RV64GC 64-bit loop + native LP64D FP == 97!)"
else
    echo "  (skipped qemu-system-riscv64 execution — ELF64 object emitted)"
fi
fi

echo ""
echo "=== HARDWARE / EMULATOR / DWARF / WASM CHECKS PASSED (mode=$MODE) ==="
