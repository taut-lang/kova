# Kova

**A fast, modular, formally verified compiler backend — LLVM-class native code with zero external toolchain.**

[![Multi-Arch CI](https://github.com/taut-lang/kova/actions/workflows/ci.yml/badge.svg)](https://github.com/taut-lang/kova/actions/workflows/ci.yml)
[![Release](https://img.shields.io/github/v/release/taut-lang/kova?label=release&color=a9441d)](https://github.com/taut-lang/kova/releases/tag/v1.5.0)
[![Lean 4 Proofs](https://img.shields.io/badge/Lean_4.36.0-10%2C848_theorems_(0_sorry)-266037)](proofs/lean4/)
[![Proof Coverage](https://img.shields.io/badge/Proof_Coverage-100.0%25_(42%2F42_LOCKED__100)-266037)](verify/pins.txt)
[![Website](https://img.shields.io/badge/docs-taut--lang.github.io%2Fkova-1d4ed8)](https://taut-lang.github.io/kova/)
[![License: MIT](https://img.shields.io/badge/license-MIT-50574a)](LICENSE)

Kova is a retargetable compiler infrastructure, optimizing code generator, and native linker written in **100% pure [Taut](https://github.com/taut-lang/taut)** (zero C glue, zero LLVM dependency). It compiles a flat 16-byte SoA arena IR (**KIR**) directly into native object files, executables, shared libraries, WebAssembly, and GPU shaders across **AArch64** (macOS / Linux / Windows ARM64), **x86_64** (Linux / Windows), **RISC-V (RV32IM / RV64GC)**, **ARM32 / Thumb-2**, **Xtensa (ESP32-S3)**, and **Wasm32** — without invoking `cc`, `ld`, or `codesign`.

> **Why *Kova*?** From Slavic *kovati* ("to forge") and Finnish *kova* ("hard / solid"). Kova powers the entire [Taut](https://taut-lang.github.io/) compiler ecosystem (`taut`, `gantry`, `carve`, `pivot`, `wasmvm`, `keel`, `p9ir`, `taut-lean`, `taut-kit`) and ships as a standalone CLI & zero-dependency C-ABI library (`libkova`) for any language frontend.

**[Website](https://taut-lang.github.io/kova/)** · **[Getting Started](https://taut-lang.github.io/kova/guide/)** · **[KIR & Target Spec](https://taut-lang.github.io/kova/spec/)** · **[Benchmarks](https://taut-lang.github.io/kova/benchmarks/)** · **[CLI & C-ABI Reference](https://taut-lang.github.io/kova/reference/)** · **[Taut Ecosystem Docs](https://taut-lang.github.io/taut/docs/compiler-and-kova/)**

---

## Verified Scorecard (`main`)

| Metric | Verified Result | Gate / Source |
| :--- | :--- | :--- |
| **Function-Level Proof Coverage** | **`8,827 / 8,827` (`100.00%`, `42 / 42 LOCKED_100`, `0 ALLOWLIST`)** | Rule `A-12` shrink-only ratchet |
| **Machine-Checked Lean 4.36.0** | **`10,848` theorems (`0 sorry`, standard axioms only)** | `kova_scripts verify-lean4` + `lake build` |
| **Runtime vs. LLVM `-O2` (Apple Silicon)** | **`1.021×` geomean** (`01_fib` **0.94×**, `03_sieve` **0.96×**, `clbg_spectral` **0.95×**, `coremark_crc16` **0.96×**) | `bash scripts/bench_vs_llvm.sh` |
| **Cold Compile Speed & Footprint** | **`1.7×–12.5×` faster cold compile**, **`2.22×` smaller binary** (`1.71 MB` vs. `3.80 MB`) | Self-hosted Stage-1 vs. LLVM Stage-0 |
| **Industry Conformance Suites** | `abi-cafe` **127/127**, Berkeley TestFloat **265,132/265,132** (`f64`/`f32`/all `f16`/all `bf16`/FMA), Wasmtime **36/36**, `llvm-dwarfdump --verify` **0 errors** | 5-platform CI (`macOS` / `Linux` / `Windows`) |
| **Zero-Leak Runtime Hygiene** | **100% `live=0`** across full unit, differential, and `MAP_JIT` suites | Perceus leak checker (`live=0`) |

---

## 30-Second Quick Start

### 1. Install Pre-Built `v1.5.0` (CLI + `libkova` + `include/kova.h`)

**macOS Universal (`arm64 + x86_64`):**

```bash
curl -fsSL https://github.com/taut-lang/kova/releases/download/v1.5.0/kova-v1.5.0-universal-apple-darwin.tar.gz \
  | tar -xz -C ~/.local
export PATH="$HOME/.local/bin:$PATH"
kova --version
```

**Linux (`x86_64` or `aarch64`):**

```bash
ARCH=$(uname -m)
curl -fsSL "https://github.com/taut-lang/kova/releases/download/v1.5.0/kova-v1.5.0-${ARCH}-unknown-linux-gnu.tar.gz" \
  | tar -xz -C ~/.local
export PATH="$HOME/.local/bin:$PATH"
kova --version
```

**Windows PowerShell (`x64` or `ARM64`):**

```powershell
$arch = if ($env:PROCESSOR_ARCHITECTURE -eq "ARM64") { "aarch64" } else { "x86_64" }
Invoke-WebRequest -Uri "https://github.com/taut-lang/kova/releases/download/v1.5.0/kova-v1.5.0-$arch-pc-windows-msvc.zip" -OutFile kova.zip
Expand-Archive -Path kova.zip -DestinationPath "$env:USERPROFILE\.kova" -Force
& "$env:USERPROFILE\.kova\bin\kova.exe" --version
```

<details>
<summary>Or build from source with Taut</summary>

```bash
git clone https://github.com/taut-lang/kova.git && cd kova
taut build main.taut --opt O2 -o ~/.local/bin/kova
taut build libkova/libkova.taut --lib shared --opt O2 --emit-header include/kova.h -o ~/.local/lib/libkova.dylib
taut build libkova/libkova.taut --lib static --no-runtime --opt O2 -o ~/.local/lib/libkova.a
```

</details>

### 2. Verify, JIT-Check & Emit Standalone Native Binaries (Zero `cc` / Zero `ld`)

```text
// examples/sum_loop.kir
module "sum_loop"

fn @sum_to(i64) -> (i64) cc(fast) {
entry(i64 %n):
    %zero = const.i64 0
    jmp loop(%n, %zero)

loop(i64 %i, i64 %acc):
    %z = const.i64 0
    %cond = icmp.sgt.i1 %i, %z
    br.hot %cond, body(), exit(%acc)

body():
    %acc2 = add.ovf.i64 %acc, %i
    %one = const.i64 1
    %i2 = sub.nsw.i64 %i, %one
    jmp loop(%i2, %acc2)

exit(i64 %res):
    ret %res
}
```

```bash
kova check examples/sum_loop.kir --mode=strict      # 3-tier SSA, type & UB verifier
kova run examples/sum_loop.kir sum_to 100           # Golden Oracle => 5050
kova verify-jit examples/sum_loop.kir sum_to 100    # Differential check: Oracle == Native AArch64
kova exe examples/sum_loop.kir aarch64 sum_bin -O2 --entry sum_to   # Built-in Mach-O linker + codesign
kova compile examples/sum_loop.kir wasm32 sum.wasm -O2              # Wasm32 output
kova emit-gpu examples/sum_loop.kir spv sum.spv                     # Binary SPIR-V 1.3 / WGSL / MSL / PTX
```

---

## Architecture

```mermaid
flowchart LR
    FE["Frontend<br/>Taut / Gantry / Carve / Pivot / Tiny-C"] --> ABI["Layer 0 · Kova-ABI<br/>SysV / Win64 / AArch64 / sret"]
    ABI --> KIR["Layer 1 · KIR & .kbc<br/>16B Flat SoA Arena · Block-Param SSA · Golden Oracle"]
    KIR --> OPT["Layer 1.5 · Verified OptPipeline<br/>AEGraph · VRP · LICM · LSR · Inline · AutoVec · ThinLTO"]
    OPT --> TP["Layer 2–4 · Out-of-Tree TargetPack (.ktpk v4)<br/>ISel · Fast -O0 / Linear-Scan RA · Post-RA Verifier · Emit"]
    TP --> LINK["Layer 4.5 · Built-in kova-link<br/>Mach-O + codesign · ELF64/32 · PE32+ · DWARF v5 / CodeView"]
    OPT --> RING2["Ring-2 Opt-In Modules<br/>Wasm32 · SIMT GPU (SPIR-V/MSL/WGSL/PTX) · GC Stackmaps · Inline Asm"]
```

- **Strict Acyclic Package DAG (`arch_dag.txt`)**: `0` upward leaks (`opt -> target`, `ir -> target`, or `ir -> verify` statically forbidden by CI).
- **Three-Tier Formal Verification Stack**:
  1. **Compile-Time Taut Contracts (`100.00% LOCKED_100`)**: Every safe function across all 42 packages proved by Stage-3 L0/Farkas/EUF + L1 Z3.
  2. **Machine-Checked Lean 4.36.0 (`10,848` theorems, `0 sorry`)**: Covers all 6 ISA encoders, binary object/CFI/SEH writers, `f16`/`bf16`/`i128` bit-exact arithmetic, register-ABI invariants, and algebraic rewrite rules, SHA-256 source-pinned via `kova check-pins`.
  3. **Live Differential & Alive2-Style Z3 Translation Validation**: `kova verify-equiv` (`2^64` `QF_BV` / `QF_ABV`), `kova fuzz-opt`, `kova tck`, and `MAP_JIT` Oracle-vs-Native parity.

---

## Performance vs. LLVM `-O2`

Measured on Apple Silicon ARM64 (15-run interleaved medians, `Kova -O3` vs. `LLVM 22 -O2`; geometric mean **`1.021×`**, reproduced via `bash scripts/bench_vs_llvm.sh`):

| Benchmark | LLVM `-O2` | **Kova `-O3`** | Runtime vs. LLVM | Cold Compile (LLVM / Kova) | Binary Size (LLVM / Kova) |
| :--- | :---: | :---: | :--- | :---: | :---: |
| **`01_fib(40)`** (recursive Fibonacci) | `282.10 ms` | **`264.19 ms`** | **6% faster (`0.94×`)** | `138 ms` / **`11 ms` (`12.5×`)** | `33.2 KB` / **`16.2 KB` (`-51%`)** |
| **`03_sieve`** (prime sieve) | `11.28 ms` | **`10.81 ms`** | **4% faster (`0.96×`)** | `304 ms` / **`65 ms` (`4.7×`)** | `34.5 KB` / `51.6 KB` |
| **`11_int_hashmap`** (200K SwissTable) | `13.78 ms` | **`14.29 ms`** | **`1.04×`** (insert **10% faster**) | `488 ms` / **`266 ms` (`1.8×`)** | `51.8 KB` / `69.7 KB` |
| **`12_list_sort`** (200K pdqsort) | `7.92 ms` | **`8.61 ms`** | **`1.09×`** (0 spills in insertion sort) | `531 ms` / **`321 ms` (`1.7×`)** | `34.8 KB` / `52.9 KB` |
| **`16_pod_record_vec`** (500K POD structs) | `5.86 ms` | **`6.41 ms`** | **`1.09×`** | `323 ms` / **`81 ms` (`4.0×`)** | `34.9 KB` / `51.8 KB` |
| **`kova/main.taut`** (self-host binary) | `3.80 MB` | **`1.71 MB`** | **Stage-1 `tck` `2.0×` faster than LLVM Stage-0** | — | `3.80 MB` / **`1.71 MB` (`-55%`)** |

---

## Supported Targets & Embedding (`libkova`)

| Architecture | Native Formats & Debug Info | ISA Extensions & Hardware Features |
| :--- | :--- | :--- |
| **AArch64** | Mach-O 64 (static/dynamic + ad-hoc `codesign`, `.dylib`), ELF64 (`.so`), PE-COFF (`0xAA64`), DWARF v5, `__compact_unwind` | NEON, `+lse`, `+aes`, `+pmull`, `+sha256`, `+crc`, `+dotprod`, `LDP`/`STP`, `FMADD` |
| **x86_64** | ELF64 (SysV static/dynamic, `.so`), PE32+ (Win64 `.exe`, `.dll`, `.idata` IAT, SEH, CodeView C13), DWARF v5 | SSE4.2, AVX2 (256-bit YMM), FMA3, BMI1/2, AES-NI, PCLMULQDQ, SHA-NI, CRC32C |
| **RISC-V 64GC / 32IM** | ELF64 (`ET_EXEC` / `ET_REL`, LP64D), ELF32 (bare-metal) | 16-bit RVC (`+c`), `+zba`, `+zbb`, `+zbc`, `+zbs`, `+zkn`, `+rvv 1.0` |
| **ARM32 / Thumb-2** | ELF32 (`EM_ARM`, Cortex-M4/M7, live `qemu-arm` verified) | Thumb-2, weak linkage, bare-metal `f16`/`bf16`/`i128` `compiler-rt` |
| **Xtensa (ESP32-S3)** | ELF32 (bare-metal, live `qemu-xtensa` verified) | Windowed ABI (`ENTRY`/`CALL8`/`RETW.N`), Density, `L32R`, HW Loops, `+mac16`, `+esp-pie` |
| **Wasm32 & GPU** | `.wasm`, WGSL, Metal MSL, binary SPIR-V 1.3 (`.spv`), CUDA PTX 8.0 | SIMD128, tailcall, `KSM0` moving-GC stackmaps, stackless coroutine splitter |

### Embed `libkova` in C, Python, or Rust

```c
#include <assert.h>
#include <stdint.h>
#include "kova.h"

int main(void) {
    assert(kova_abi_version() == 700);
    const char* kir = "module \"demo\"\nfn @mix(i64, i64) -> (i64) cc(c) {\n"
                      "bb0(i64 %a, i64 %b):\n  %k = const.i64 3\n"
                      "  %p = mul.wrap.i64 %a, %k\n  %r = add.wrap.i64 %p, %b\n  ret %r\n}\n";
    assert(kova_verify_kir_cstr((const uint8_t*)kir) == 1);
    assert(kova_jit_eval_2_i64((const uint8_t*)kir, (const uint8_t*)"mix", 17, 25) == 76);
    kova_compile_kir_file((const uint8_t*)kir, 1, 2, (const uint8_t*)"mix.o"); // AArch64 -O2
    return 0;
}
```

Ready-to-use bindings ship in **[bindings/python/kova.py](bindings/python/kova.py)**, **[bindings/rust/kova-sys](bindings/rust/kova-sys)**, and the zero-dependency Tiny-C frontend **[examples/tiny_c_frontend/tinyc_kova.py](examples/tiny_c_frontend/tinyc_kova.py)**.

---

## Documentation & Verification Commands

- **Website**: [taut-lang.github.io/kova](https://taut-lang.github.io/kova/) · **Docs Index**: [docs/README.md](docs/README.md) · **ISA Matrix**: [docs/ISA_COMPLETENESS_MATRIX.md](docs/ISA_COMPLETENESS_MATRIX.md)
- **Normative Specs**: [KIR v0.1](docs/spec/kir-v0.1.md) · [Target Contract v0.1](docs/spec/target-contract-v0.1.md) · [v1.0+ Stability](docs/spec/v1.0-stability.md) · [Roadmap](docs/roadmap.md)

```bash
taut fmt --check .                                      # Formatting check
taut check main.taut                                    # Full compile-time formal verification
taut test --backend kova main.taut                      # Full zero-leak test suite (live=0)
kova check-pins                                         # SHA-256 source-to-Lean proof pin audit
cd proofs/lean4 && lake build                           # Machine-checked Lean 4.36.0 proofs (0 sorry)
kova pack-check && kova verify-rules && kova fuzz-opt 100 && kova tck 30
```

## License

Kova is open source under the [MIT License](LICENSE).
