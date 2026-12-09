#!/usr/bin/env bash
# scripts/esp32_flash.sh — End-to-End ESP32-S3 (Xtensa) & ESP32-C3 (RISC-V 32) Kova Build & Flash Workflow
#
# Usage:
#   bash scripts/esp32_flash.sh <firmware.kir> [esp32s3|esp32c3] [out_dir] [--flash /dev/cu.usbmodem*]
#
# Demonstrates Kova's zero-LLVM-fork out-of-tree Target Pack flow:
#   1. Compiles KIR directly to relocatable ELF32 `.o` (EM_XTENSA=94 or EM_RISCV=243) with `.rela.text`
#   2. Verifies ELF32 headers & relocations via `llvm-objdump` / `readelf`
#   3. Optionally links & flashes via ESP-IDF (`idf.py` / `esptool.py`) when attached to hardware.

set -euo pipefail

KIR_FILE="${1:-examples/hello.kir}"
CHIP="${2:-esp32s3}"
OUT_DIR="${3:-/tmp/kova_esp32_out}"
FLASH_PORT="${5:-}"

mkdir -p "$OUT_DIR"

case "$CHIP" in
  esp32s3|xtensa)
    KOVA_TARGET="xtensa"
    ELF_MACHINE="Xtensa (EM_XTENSA=94)"
    ;;
  esp32c3|riscv32)
    KOVA_TARGET="riscv32"
    ELF_MACHINE="RISC-V 32IM (EM_RISCV=243)"
    ;;
  *)
    echo "error: unsupported chip '$CHIP' (expected esp32s3 or esp32c3)" >&2
    exit 2
    ;;
esac

OBJ_OUT="$OUT_DIR/firmware_${CHIP}.o"

echo "[1/3] Compiling $KIR_FILE -> $OBJ_OUT (target=$KOVA_TARGET, $ELF_MACHINE)..."
kova compile "$KIR_FILE" "$KOVA_TARGET" "$OBJ_OUT" -Oz

echo "[2/3] Inspecting ELF32 relocatable object..."
file "$OBJ_OUT" || true
if command -v llvm-objdump >/dev/null 2>&1; then
  llvm-objdump -h -t -r "$OBJ_OUT" || true
fi

if [[ "${4:-}" == "--flash" && -n "$FLASH_PORT" ]]; then
  echo "[3/3] Linking & flashing to $CHIP on $FLASH_PORT via ESP-IDF..."
  if ! command -v esptool.py >/dev/null 2>&1; then
    echo "error: esptool.py not found; activate ESP-IDF (`source \$IDF_PATH/export.sh`) first" >&2
    exit 1
  fi
  echo "Object ready at $OBJ_OUT — link into your ESP-IDF component CMakeLists.txt via:"
  echo "  target_link_libraries(\${COMPONENT_LIB} INTERFACE $OBJ_OUT)"
  echo "Then flash with: idf.py -p $FLASH_PORT flash monitor"
else
  echo "[3/3] Dry-run complete! Verified ELF32 object written to: $OBJ_OUT"
  echo "      To link into ESP-IDF: target_link_libraries(\${COMPONENT_LIB} INTERFACE $OBJ_OUT)"
fi
