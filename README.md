# Kova

**A fast, modular, formally verified compiler backend — native speed with zero external toolchain.**

[![Multi-Arch CI](https://github.com/taut-lang/kova/actions/workflows/ci.yml/badge.svg)](https://github.com/taut-lang/kova/actions/workflows/ci.yml)
[![Release](https://img.shields.io/github/v/release/taut-lang/kova?label=release&color=a9441d)](https://github.com/taut-lang/kova/releases/tag/v1.3.4)
[![Website](https://img.shields.io/badge/docs-taut--lang.github.io%2Fkova-266037)](https://taut-lang.github.io/kova/)
[![License: MIT](https://img.shields.io/badge/license-MIT-50574a)](LICENSE)

Kova is a retargetable compiler infrastructure, optimizing code generator, and native linker written in 100% pure [Taut](https://github.com/taut-lang/taut) (zero C glue). It compiles a flat, 16-byte arena IR (**KIR**) directly to native object files, executables, shared libraries, WebAssembly, and GPU shaders across **AArch64** (macOS / Linux / Windows ARM64), **x86_64** (Linux / Windows), **RISC-V (RV32IM / RV64GC)**, **ARM32 / Thumb-2 (Cortex-M4/M7)**, **Xtensa (ESP32-S3)**, and **Wasm32** — without invoking `cc`, `ld`, or `codesign`.

> **Why *Kova*?** Derived from Slavic *kovati* ("to forge") and Finnish *kova* ("hard / solid"). Kova serves as the native code-generation backend for [Taut](https://taut-lang.github.io/) (`taut build --backend kova`) and as a standalone CLI & embeddable C-ABI library (`libkova`) for any programming language frontend.

**[Website](https://taut-lang.github.io/kova/)** · **[Getting Started](https://taut-lang.github.io/kova/guide/)** · **[KIR & Target Spec](https://taut-lang.github.io/kova/spec/)** · **[Benchmarks](https://taut-lang.github.io/kova/benchmarks/)** · **[CLI & C-ABI Reference](https://taut-lang.github.io/kova/reference/)** · **[中文简介 (Website)](https://taut-lang.github.io/kova/)**

---

## Highlights

- **LLVM-Class Speed at a Fraction of the Compile Time**: **`1.021×`** geometric-mean runtime vs. LLVM `-O2` across 5 Apple Silicon ARM64 benchmarks (`01_fib` **6% faster**, `03_sieve` **4% faster**) and **`1.05×`** geometric-mean runtime across all 6 industry **PolyBench/CLBG/CoreMark** kernels (`clbg_spectral` **0.95×**, `coremark_crc16` **0.96×** via reflected GF(2) CRC-8 `.rodata` LUT, `poly_gemm_128` **1.00×**, `clbg_nbody_200k` **1.05×**, `poly_jacobi2d` **1.20×** via 2D-stencil delta-hoisting & 2× `v128` auto-vectorization), with **`11×–34×` faster cold compilation** and **`2.22×` smaller self-hosted binary** (`1.71 MB` vs. `3.80 MB`).
- **Zero-`cc` / Zero-`ld` Native Output & Full Toolchain Capabilities**: Emit static & dynamic Mach-O (with built-in ad-hoc SHA-256 `codesign`), ELF64 (`PT_INTERP` / `DT_RELA` + `.eh_frame` DWARF CFI), PE32+ (AMD64 & ARM64 `0xAA64` `.idata` IAT + packed SEH `.pdata`), ELF32 (ARM32 Thumb-2 `EM_ARM` with weak linkage & live `qemu-arm` verification, RV32IM, Xtensa), shared libraries (`.dylib` / `.so` / `.dll`), **DWARF v5** (`DW_UT_compile` / `.debug_loclists` / automatic `DW_TAG_inlined_subroutine` via `DW_AT_abstract_origin`, 0 errors & 0 warnings in `llvm-dwarfdump --verify`) & **Windows CodeView C13** (`.debug$S` / `.debug$T`), IR-level sanitizers (`--sanitize=ubsan|asan|cov|all`), ThinLTO summary-indexed LTO, bare-metal `f16`/`bf16`/`i128` `kova compiler-rt`, structured `inline_asm`, Wasm32, and GPU kernels (WGSL / Metal MSL / binary SPIR-V 1.3 / CUDA PTX) from one binary.
- **Formally Verified & Industry-Suite Audited**: **`24,508`** compile-time Taut proofs (`taint=0`), **`2,337 / 2,337`** machine-checked **Lean 4** theorems across 10 modules (`0 sorry`, covering all 6 ISA encoders, binary object/CFI/SEH formats, `f16`/`bf16`/`i128` bit-exact runtime proofs, rule prover & abstract domains), **`19 / 19`** live Z3 `2⁶⁴` proofs (50+ Track-B rules, universal `2¹²⁸` GF(2) CRC-8 LUT equivalence, and multi-block `QF_ABV` memory Alive2 TV), plus **5 industry verification suites** (`abi-cafe` **127/127** Clang↔Kova incl. `__uint128_t` pairs, Csmith/YARPGen-style **60/60 + 15 Z3 TV**, Berkeley TestFloat **265,132/265,132** bit-exact `f64` + `f32` + ALL 65,536 `f16` + ALL 65,536 `bf16` + FMA, Wasmtime Core Spec **36/36** + live Apple Metal AIR, and 6-kernel PolyBench/CLBG/CoreMark benchmarks).
- **Out-of-Tree First Target Packs (`.ktpk`)**: Composable ISA overlays (`aarch64+lse`, `x86_64+avx2`, `riscv64+zbb`, `xtensa+esp-pie`), non-standard hardware primitives (windowed registers, hardware loops, Harvard address spaces), and a 6-engine conformance kit (`kova tck`).
- **Embeddable Everywhere (`libkova`)**: Zero-runtime static archives (`libkova.a` / `kova.lib`), strict-symbol-isolated shared libraries (`libkova.dylib` / `libkova.so` / `kova.dll`, 0 leaked internal symbols), generated C99 header (`include/kova.h`), and ready-to-use C, Rust (`kova-sys`), and Python 3 (`bindings/python/kova.py`) bindings.

---

## Quick Start

### 1. Install a Pre-Built Release (`v1.3.4`)

Pre-built archives include `bin/kova`, shared & static `libkova`, `include/kova.h`, and `lib/pkgconfig/kova.pc` (with verified `SHA256SUMS.txt` on every release):

**macOS Universal Binary (`arm64 + x86_64`):**

```bash
curl -fsSL https://github.com/taut-lang/kova/releases/download/v1.3.4/kova-v1.3.4-universal-apple-darwin.tar.gz \
  | tar -xz -C ~/.local
export PATH="$HOME/.local/bin:$PATH"
kova --version
```

**Linux (`x86_64` or `aarch64`):**

```bash
ARCH=$(uname -m) # x86_64 or aarch64
curl -fsSL "https://github.com/taut-lang/kova/releases/download/v1.3.4/kova-v1.3.4-${ARCH}-unknown-linux-gnu.tar.gz" \
  | tar -xz -C ~/.local
export PATH="$HOME/.local/bin:$PATH"
kova --version
```

**Windows PowerShell (`x64` or `ARM64`):**

```powershell
$arch = if ($env:PROCESSOR_ARCHITECTURE -eq "ARM64") { "aarch64" } else { "x86_64" }
$url  = "https://github.com/taut-lang/kova/releases/download/v1.3.4/kova-v1.3.4-$arch-pc-windows-msvc.zip"
Invoke-WebRequest -Uri $url -OutFile kova.zip
Expand-Archive -Path kova.zip -DestinationPath "$env:USERPROFILE\.kova" -Force
& "$env:USERPROFILE\.kova\bin\kova.exe" --version
```

<details>
<summary>Or build from source with Taut</summary>

```bash
git clone https://github.com/taut-lang/kova.git
cd kova
taut build main.taut --opt O2 -o ~/.local/bin/kova
taut build libkova/libkova.taut --lib shared --opt O2 --emit-header include/kova.h -o ~/.local/lib/libkova.dylib
taut build libkova/libkova.taut --lib static --no-runtime --opt O2 -o ~/.local/lib/libkova.a
```

</details>

---

## Kova by Example

### 1. Write Block-Parameter SSA KIR — Compile Directly to Native Code

Kova IR (**KIR**) eliminates Phi nodes in favor of typed basic-block parameters, supports first-class checked overflow (`add.ovf`), multi-value returns, guaranteed tailcalls (`cc(tailcc)`), and branch probability hints (`br.hot` / `br.cold`).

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

Verify, execute on the Golden Oracle interpreter, JIT-verify on Apple Silicon, or emit a standalone executable — with **zero external compiler or linker**:

```bash
kova check examples/sum_loop.kir --mode=strict      # Verify SSA, types & UB rules
kova run examples/sum_loop.kir sum_to 100           # Golden Oracle => 5050
kova verify-jit examples/sum_loop.kir sum_to 100    # Differential check: Oracle == Native AArch64
kova compile examples/sum_loop.kir aarch64 sum.o -O2 -g
kova exe examples/sum_loop.kir aarch64 sum_bin -O2 --entry sum_to
kova compile examples/sum_loop.kir wasm32 sum.wasm -O2
kova emit-gpu examples/sum_loop.kir spv sum.spv     # Binary SPIR-V 1.3 (or wgsl/msl/cuda)
```

### 2. Zero-`cc` Dynamic Executables & Shared Libraries

Link against system dynamic libraries (`libSystem.B.dylib`, `libc.so.6`, `msvcrt.dll`) or emit production shared libraries (`.dylib` / `.so` / `.dll`) directly from Kova:

```bash
# Dynamic Mach-O executable calling libSystem.B.dylib strlen (with built-in ad-hoc codesign)
kova exe dyn.kir aarch64 ./dyn_bin -O2 --dynamic --entry main

# Dynamic Linux ELF64 executable linking against libc.so.6
kova exe dyn.kir x86_64-linux ./dyn_bin -O2 --dynamic --entry main

# Zero-cc/ld shared library (.dylib / .so / .dll)
kova compile examples/sum_loop.kir aarch64 ./libdemo.dylib -O2 --shared
```

### 3. Catch Frontend Bugs Early: 3-Tier `kova check` & Alive2-Style `verify-equiv`

Frontend authors targeting Kova get built-in static analysis and formal equivalence checking:

```bash
# 3-tier static verifier (off | bugfind | strict): catches div-by-zero, null deref,
# invalid shift width, stack-slot OOB, and load.invariant alias contradictions
kova check app.kir --mode=bugfind

# Export 64-bit QF_BV equivalence obligation for Z3 (Alive2-style refinement proof)
kova verify-equiv before.kir after.kir --fn compute --out equiv.smt2
z3 equiv.smt2   # unsat => optimization is sound for all 2^64 inputs
```

### 4. Embed `libkova` in C, Rust, or Python

Kova exports a stable C-ABI (`kova_abi_version() == 700`) with zero leaked runtime symbols:

```c
#include <assert.h>
#include <stdint.h>
#include "kova.h"

static const char* KIR =
    "module \"demo\"\n"
    "fn @mix(i64, i64) -> (i64) cc(c) {\n"
    "bb0(i64 %a, i64 %b):\n"
    "  %k = const.i64 3\n"
    "  %p = mul.wrap.i64 %a, %k\n"
    "  %r = add.wrap.i64 %p, %b\n"
    "  ret %r\n"
    "}\n";

int main(void) {
    assert(kova_abi_version() == 700);
    assert(kova_verify_kir_cstr((const uint8_t*)KIR) == 1);
    int64_t val = kova_jit_eval_2_i64((const uint8_t*)KIR, (const uint8_t*)"mix", 17, 25);
    assert(val == 76); // 17 * 3 + 25
    kova_compile_kir_file((const uint8_t*)KIR, 1, 2, (const uint8_t*)"mix.o"); // AArch64 -O2
    return 0;
}
```

Or drive `libkova` directly from **Python 3** ([bindings/python/kova.py](bindings/python/kova.py)) or **Rust** ([bindings/rust/kova-sys](bindings/rust/kova-sys)):

```python
from bindings.python.kova import Kova, TARGET_RISCV64
k = Kova()
assert k.abi_version() == 700
assert k.jit_eval_2_i64(kir_src, "mix", 7, 11) == 32
```

### 5. Use Kova from Any Language Frontend

Kova is language-agnostic. The included zero-dependency Tiny-C frontend ([examples/tiny_c_frontend/tinyc_kova.py](examples/tiny_c_frontend/tinyc_kova.py)) compiles C directly to native executables via Kova in **~2.2 ms**:

```bash
python3 examples/tiny_c_frontend/tinyc_kova.py examples/tiny_c_frontend/demo.c --run
```

---

## Performance vs. LLVM `-O2`

Measured on Apple Silicon ARM64 (15-run interleaved medians, `Kova v1.3.3+ -O3` vs. `LLVM 22 -O2`; geometric mean runtime **`1.021×` LLVM `-O2`**, reproduced via `bash scripts/bench_vs_llvm.sh`):

| Benchmark | LLVM `-O2` | **Kova `-O3`** | Runtime vs. LLVM | Cold Compile (LLVM / Kova) | Binary Size (LLVM / Kova) |
| :--- | :---: | :---: | :--- | :---: | :---: |
| **`01_fib(40)`** (recursive Fibonacci) | `282.10 ms` | **`264.19 ms`** | **6% faster (`0.94×`)** | `138 ms` / **`11 ms` (12.5×)** | `33.2 KB` / **`16.2 KB` (-51%)** |
| **`03_sieve`** (prime sieve) | `11.28 ms` | **`10.81 ms`** | **4% faster (`0.96×`)** | `304 ms` / **`65 ms` (4.7×)** | `34.5 KB` / `51.6 KB` |
| **`11_int_hashmap`** (200K SwissTable Map) | `13.78 ms` | **`14.29 ms`** | **`1.04×`** (insert phase **10% faster**) | `488 ms` / **`266 ms` (1.8×)** | `51.8 KB` / `69.7 KB` |
| **`12_list_sort`** (200K pdqsort + lower_bound) | `7.92 ms` | **`8.61 ms`** | **`1.09×`** (0 spills in insertion sort) | `531 ms` / **`321 ms` (1.7×)** | `34.8 KB` / `52.9 KB` |
| **`16_pod_record_vec`** (500K POD structs) | `5.86 ms` | **`6.41 ms`** | **`1.09×`** (cold slow-path sunk) | `323 ms` / **`81 ms` (4.0×)** | `34.9 KB` / `51.8 KB` |
| **`kova/main.taut`** (1,427-fn self-host Stage-1) | `3.80 MB` | **`1.71 MB`** | **Stage-1 `fuzz-opt` 24% & `tck` 2.0× faster than LLVM Stage-0** | — | `3.80 MB` / **`1.71 MB` (-55%)** |

---

## Supported Targets & Release Matrix

### Compilation Targets

| Architecture | Object / Binary Formats | ISA Extensions & Hardware Features |
| :--- | :--- | :--- |
| **AArch64** | Mach-O 64 (static/dynamic + ad-hoc `codesign`, `.dylib`), ELF64 (`.so`), PE-COFF (`0xAA64` + CodeView), DWARF v5, `__compact_unwind` | NEON, `+lse`, `+aes`, `+pmull`, `+sha256`, `+crc`, `+dotprod`, `LDP`/`STP`, `FMADD` |
| **x86_64** | ELF64 (SysV static/dynamic, `.so`), PE-COFF + PE32+ (Win64 `.exe`, `.dll`, `.idata` IAT, SEH, CodeView), DWARF v5 | SSE4.2, AVX2 (256-bit YMM + `vzeroupper`), FMA3, BMI1/2, AES-NI, PCLMULQDQ, SHA-NI, CRC32C, `>=4KB` stack probe |
| **RISC-V 64GC / 32IM** | ELF64 (`ET_EXEC` / `ET_REL`, LP64D), ELF32 (bare-metal) | 16-bit RVC (`+c`), `+zba` (`SH1/2/3ADD`), `+zbb`, `+zbc`, `+zbs`, `+zkn`, `+rvv 1.0` |
| **Xtensa (ESP32-S3)** | ELF32 (bare-metal) | Windowed ABI (`ENTRY`/`CALL8`/`RETW.N`), 16-bit Density, `L32R`, HW Loops (`LOOPNEZ`), `+mac16`, `+fp`, `+esp-pie` 128-bit AI SIMD |
| **WebAssembly** | `.wasm` binary (Wasm32) | SIMD128, tailcall, Table/Elem, `.data`/`.bss` |
| **Ring-2 GPU & Runtime** | WGSL, Apple Metal MSL, binary **SPIR-V 1.3** (`.spv`), CUDA PTX 8.0 (`sm_80`) | Precise moving-GC stackmaps (`KSM0`), general multi-suspend stackless coroutine splitter |

### Pre-Built Host Releases & CI

Every PR and `main` commit runs the **5-platform CI suite** and the **full 5-platform release packaging + archive verification pipeline**:

| Host Platform | Release Archive | CI Runner |
| :--- | :--- | :--- |
| **macOS (Apple Silicon + Intel)** | `kova-v1.3.4-universal-apple-darwin.tar.gz` (`arm64 + x86_64`) | `macos-15` |
| **Linux x86_64** | `kova-v1.3.4-x86_64-unknown-linux-gnu.tar.gz` | `ubuntu-latest` |
| **Linux AArch64** | `kova-v1.3.4-aarch64-unknown-linux-gnu.tar.gz` | `ubuntu-24.04-arm` |
| **Windows x64** | `kova-v1.3.4-x86_64-pc-windows-msvc.zip` (`PE 0x8664`) | `windows-latest` |
| **Windows ARM64** | `kova-v1.3.4-aarch64-pc-windows-msvc.zip` (`PE 0xAA64`) | `windows-11-arm` |

---

## Architecture & Formal Verification

```text
Frontend (Taut / Tiny-C / Custom)
  └─► Layer 0:   Kova-ABI       Declarative C/SysV/Win64/stdcall layout, sret & C11 .h export
  └─► Layer 1:   KIR & .kbc     16B flat SoA arena, Block-Param SSA, Golden Oracle, SHA-256 ICF
  └─► Layer 1.5: OptPipeline    4-stage monotonic passes (AEGraph, VRP, LICM, LSR, Inline, AutoVec, .kpgo)
  └─► Layer 2–4: TargetPack     Out-of-tree .ktpk v4 ISel, Fixed-Reg CFG RA, Post-RA Verifier & Emit
  └─► Layer 4.5: kova-link      In-memory Mach-O / ELF / PE / Wasm static + dynamic linker (zero cc/ld)
  └─► Ring 2:    Opt-in Mods    mod_wasm · mod_simt (WGSL/MSL/SPIR-V/PTX) · mod_gc (KSM0) · mod_asm
```

**Verification & Quality Gates:**
- **`20,337`** compile-time Taut proofs (`19,703 L0-fast + 634 L1-Z3`, 0 taint, SHA-256 receipt audited in CI)
- **`1,744 / 1,744`** Lean 4 instruction encoder & rule-prover theorems (`kova_scripts verify-lean4`, `0 sorry`)
- **`15 / 15`** QF_BV rewrite rules + **`5 / 5`** live Z3 `2⁶⁴` proofs (`scripts/verify_smt_z3.py`)
- **`87 / 87`** zero-leak AOT tests (`live=0`), `87/87` ASan+UBSan, `87/87` self-hosted `--backend kova`, Stage-0 == Stage-1 bit-identical `__TEXT,__text`
- **6/6** real emulation & verification suite (`scripts/run_qemu_tests.sh`: Apple Silicon RW `__DATA`, QEMU `riscv32` / `riscv64c` / `xtensa`, `wasmtime`, `llvm-dwarfdump --verify`)
- Strict acyclic package DAG (`0` `opt -> target`, `ir -> target`, or `ir -> verify` leaks)

---

## Why Kova?

| Challenge in Legacy Backends | Kova's First-Principles Solution |
| :--- | :--- |
| **Monolithic bloat & 3 ISel frameworks** | Flat 16B SoA Arena IR, Block-Parameter SSA (no Phi nodes), single unified pipeline |
| **Slow compiles & external linker overhead** | Function-level lock-free parallelism, content-addressed `KMIR` disk cache, built-in `kova-link` + `kova-builtins.kbc` |
| **Cross-arch ABI & semantics drift** | Built-in `Kova-ABI` engine, capability-driven legalizer, `.kisa` SMT proofs & 6-engine `kova tck` |
| **Out-of-tree hardware lock-out (ESP32 / custom ISA)** | First-class `.ktpk` Target Packs, composable ISA overlays, windowed regs, hardware loops & Harvard address spaces |
| **Scope creep / over-fitting to one language** | Strict Three-Ring architecture: minimal orthogonal Core (Ring 1) + opt-in modules (Ring 2) + clear upper boundary (Ring 3) |

---

## Documentation & Specifications

- **Website**: [taut-lang.github.io/kova](https://taut-lang.github.io/kova/) (bilingual EN / 中文)
- **Docs Index**: [docs/README.md](docs/README.md) — organized guide to all specs, design docs, ADRs, and roadmap
- **Normative Specs**:
  - [KIR v0.1 Specification](docs/spec/kir-v0.1.md)
  - [Target Contract v0.1 Specification](docs/spec/target-contract-v0.1.md)
  - [v1.0+ Stability & Compatibility Guarantees](docs/spec/v1.0-stability.md)
- **Architecture & Design Docs** (中文详述):
  - [00 · Vision & Diagnosis](docs/00-vision-and-diagnosis.md) · [01 · Architecture Overview](docs/01-architecture-overview.md) · [02 · IR & Optimization](docs/02-ir-and-optimization.md) · [03 · Target Pack & Hardware](docs/03-target-pack-and-hardware.md)
  - [04 · ABI & Consistency](docs/04-abi-and-consistency.md) · [05 · Architecture Decisions](docs/05-decisions-and-open-questions.md) · [06 · Language Landscape & Boundaries](docs/06-language-landscape-and-boundaries.md) · [07 · Taut Synergy & Self-Hosting](docs/07-taut-synergy-and-self-hosting.md)
  - [08 · Cross-Compilation & Linking](docs/08-cross-compilation-and-linking.md) · [09 · Phase 0.5 Spike Report](docs/09-phase0.5-spike-report.md) · [10 · Per-Layer Formal Verification](docs/10-per-layer-formal-verification.md) · [11 · ISA Extensions & Orthogonal ABI](docs/11-isa-extensions-and-intrinsics.md) · [Roadmap](docs/roadmap.md)

---

## Contributing & Verification Commands

```bash
taut fmt --check .                                      # Formatting check
taut check --tests main.taut                            # Full 20,337-proof formal verification
taut test --backend aot main_test.taut                  # 87/87 zero-leak AOT tests
taut build tools/kova_scripts/main.taut --opt O2 -o /tmp/kova_scripts && /tmp/kova_scripts verify-lean4  # 1,744/1,744 Lean 4 machine-checked proofs
kova pack-check && kova verify-rules && kova fuzz-opt 100 && kova tck 30
bash scripts/run_qemu_tests.sh                          # 6/6 Hardware / QEMU / Wasm / DWARF suite
```

## License

Kova is open source under the [MIT License](LICENSE).
