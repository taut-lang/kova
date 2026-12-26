# Kova Multi-Arch ISA Completeness Matrix & Audit Closure (`kova#89 §1`)

> **Scope**: Machine-checked, empirical completeness audit across Kova's **5 primary architectures** (`aarch64`, `x86_64`, `x86_32`, `riscv64`, `wasm32`) covering every `KirOp` (`ir/types.taut`), every `KirIntrinsic` (`ir/intrin.taut`), every `MirOp` (`backend/mir/mir.taut`), `mod_asm` multi-dialect assembly (`GAS`/`Intel`/`NASM`/`Plan 9`), and Track-C post-emit machine-code verification.
>
> **Automated Permanent Gate**: [`isa_completeness_audit_test.taut`](../isa_completeness_audit_test.taut) (compiles multi-op matrices across all 5 targets at both `-O0` and `-O2`, checks `verify_ssa_cfg` + Track-C clobbers, runs fail-closed negative controls, and validates live differential parity against `ir.eval_func` + `wasm-tools validate`).

---

## 1. Executive Summary — BEFORE vs AFTER (5-Arch Closure)

| Capability Area | `aarch64` (Before -> After) | `x86_64` (Before -> After) | `x86_32` (Before -> After) | `riscv64` (Before -> After) | `wasm32` (Before -> After) |
|---|---|---|---|---|---|
| **`i1`/`i8`/`i16`/`i32`/`i64` Core ALU & Casts** | `sext i1` & narrow `*.ovf` bugs -> **100% Exact** | `sext i1`, `M_LOAD` sext, narrow `*.ovf` bugs -> **100% Exact** | `M_ICMP_SET` imm, `M_TRUNC` bits, narrow `*.ovf` bugs -> **100% Exact** | `M_SUB_IMM -2048`, 64b shifts `32..63`, `sdiv/udiv i32`, narrow `*.ovf`, `M_LOAD` sext/disp, `M_CMP_IMM_BR` -> **100% Exact** | Narrow `i8`/`i16` div/rem/shift/ovf & `OP_NEG` ovf gaps -> **100% Exact** |
| **Bitops (`clz`/`ctz`/`popcnt`/`bswap`/`bitrev`/`rotl`/`rotr`)** | `bswap i8` bug -> **100% Exact** | `clz`/`ctz`/`popcnt` assumed BMI1, `bswap i8` -> **100% Exact** (gated on `FEAT_BMI1` + SWAR fallback) | `bswap i8` & narrow `<32b` bitops -> **100% Exact** | `umulh/smulh i32`, `bswap i8/16/32`, narrow `<32b` -> **100% Exact** | `bswap`/`bitrev` missing, narrow `<32b` bitops -> **100% Exact** |
| **Saturating & 128-bit Carry/Borrow (`sat_*`, `add128`, `sub128`)** | `sat_add_s`/`sat_sub_s` `i8`/`i16` wrong bounds -> **100% Exact** | `sat_add_s`/`sat_sub_s` `i8`/`i16` wrong bounds -> **100% Exact** | Soft64 `add128`/`sub128`/`bf16`/`f16`/`cycle` missing -> **100% Exact** | `sat_add_s`/`sat_sub_s` `i8`/`i16` wrong bounds -> **100% Exact** | `sat_*`, `add128_carry`, `sub128_borrow`, `bf16`/`f16`, `cycle` missing -> **100% Exact** |
| **IEEE-754 FP (`f32`/`f64`, `fma`, `sqrt`, `copysign`, `round`, `min`/`max`, `fcmp`, `i64<->fp`)** | **100% Exact** | **100% Exact** | Soft64 `i64<->f32/f64` missing, `xmm7` alias in `M_FPTOUI`, `copysign`/`round`/`fminimum`/`fmaximum` missing -> **100% Exact** (sticky-collapsed `u64->f32`, SSE2) | `M_FCMP_SET` `One` `rd==30` alias, narrow `sitofp`/`uitofp`, `M_FMADD` missing, `floor/ceil/trunc/rint` overflowed `2^52` & lost `-0.0` -> **100% Exact** | `FCMP_ONE` returned `true` on NaN, `fmin`/`fmax` vs `fminimum`/`fmaximum` -> **100% Exact** |
| **Bulk Memory (`memcpy`/`memmove`/`memset`/`memcmp`)** | **100% Exact** | **100% Exact** | `memmove` ignored `dst > src` overlap -> **100% Exact** (backward `std; rep movsb; cld`) | **Showstopper**: `memmove` `bltu +36` skipped backward loop (copied 0 bytes on `src < dst`) -> **100% Exact** (`+40`) | `memcmp` missing -> **100% Exact** |
| **Atomics & C-ABI (`byval`, `sret`, `tailcall`, `switch`, `call_indirect`)** | **100% Exact** | **100% Exact** | `M_BYVAL_COPY_OUT` missing -> **100% Exact** | `M_BYVAL_ARG_ADDR`/`M_BYVAL_COPY_OUT` missing -> **100% Exact** | **100% Exact** (Wasm tail calls `0x12`/`0x13` + structured relooper) |
| **`V128` SIMD (`M_V128_*` & `INTRIN_V128_*`)** | **100% Exact** (NEON) | **100% Exact** (SSE2/SSE4.1/AVX2) | **Missing** (`Err`) -> **100% Exact** (pure baseline non-REX SSE2, 8-inst `pmuludq` `mul_i32`, zero SSE4.1!) | **Missing** (`Err`) -> **100% Exact** (16B stack-slot scalarized fallback + RVV `target_op`) | **100% Exact** (Wasm 2.0 `0xFD` SIMD128) |
| **OS-Kernel System Ops (`OP_TARGET_OP`)** | Only basic barriers -> **100% Exact** (`dmb_sy`/`dsb_*`/`wfi`/`wfe`/`sev`/`sevl`/`eret`/`svc`/`hvc`/`smc`/`tlbi_*`/`mrs`/`msr`) | **100% Exact** (CR/MSR/CPUID/RDTSC/SYSCALL/SYSRET/IRETQ/HLT/CLI/STI/IN/OUT/LGDT/LIDT/LTR/INVLPG) | **100% Exact** (protected-mode CR0/2/3/4, MSR, CPUID, RDTSC, IRET, HLT, CLI, STI, IN/OUT, LGDT/LIDT/LTR/INVLPG) | Only RVV/basic -> **100% Exact** (`ecall`/`ebreak`/`sret`/`mret`/`wfi`/`fence_i`/`sfence_vma`/`csrr`/`csrw`) | Portable barriers/nop + `cpu.detect_feats`; native kernel ops **fail closed** (`Err`) |
| **`mod_asm` Multi-Dialect Assembler** | **100% Exact** (GAS/Plan 9) | **100% Exact** (GAS/Intel/Plan 9) | **Missing** -> **100% Exact** (`mod_asm/emit_x86_32.taut`, GAS/Intel/Plan 9 -> `ELF32 EM_386`, rejects `rax..r15`/`rip`/`cr8`/`sil..dil`) | **100% Exact** (GAS/Plan 9) | **N/A** (structured Wasm bytecode target; no native text asm) |
| **Track-C Post-Emit Machine-Code Verifier** | Always-on (`emit_clobber_verify.taut`) | Always-on (`emit_clobber_verify.taut`) | **Missing** -> **Always-on** (`backend/codegen/emit_clobber_x86_32.taut`, non-REX 32-bit decoder + stack balance) | Always-on (`emit_clobber_rv64.taut`, updated for `M_V128_*` & `M_BYVAL_COPY_OUT`) | Wasm stack/type verifier (`wasm-tools validate` + `KovaWasmMetatheory.lean`) |

---

## 2. Detailed `KirOp` × 5-Architecture Matrix (`ir/types.taut`)

Legend: **FULL** = native/legalized lowering verified end-to-end; **S64** = legalized via exact soft-64 pass (`legalize_soft64*.taut`); **NA** = intentionally non-applicable (fails closed with `Err`).

| `KirOp` Group | `aarch64` | `x86_64` | `x86_32` | `riscv64` | `wasm32` | Notes |
|---|---|---|---|---|---|---|
| Constants (`CONST_INT`, `CONST_FLOAT`, `CONST_NULL`, `GLOBAL_ADDR`, `FUNC_ADDR`, `UNDEF`) | FULL | FULL | FULL (S64 `i64`) | FULL | FULL | |
| Int Arithmetic (`ADD`, `SUB`, `MUL`, `SDIV`, `UDIV`, `SREM`, `UREM`, `NEG`) + `FLAG_OVF` (`i8..i64`) | FULL | FULL | FULL (S64 `i64`) | FULL | FULL | Narrow `i8`/`i16`/`i32` overflow traps verified across all 5 |
| Int Bitwise & Shifts (`AND`, `OR`, `XOR`, `NOT`, `SHL`, `LSHR`, `ASHR`) (`i1..i64`) | FULL | FULL | FULL (S64 `i64`) | FULL | FULL | Narrow `<32b` normalization + RV64 6-bit shift counts verified |
| Int Compares & Casts (`ICMP`, `ZEXT`, `SEXT`, `TRUNC`, `BITCAST`, `PTRTOINT`, `INTTOPTR`) | FULL | FULL | FULL (S64 `i64`) | FULL | FULL | `SEXT i1` (`0 -> 0, 1 -> -1`) proved in Lean 4 |
| IEEE-754 FP (`FADD`, `FSUB`, `FMUL`, `FDIV`, `FNEG`, `FCMP`, `FEXT`, `FTRUNC`) | FULL | FULL | FULL | FULL | FULL | `FCMP_ONE` NaN=false proved in `KovaWasmMetatheory.lean` |
| FP <-> Int Casts (`SITOFP`, `UITOFP`, `FPTOSI`, `FPTOUI`) (`i8..i64` <-> `f32`/`f64`) | FULL | FULL | FULL (S64 `i64`) | FULL | FULL | Soft64 `u64->f32` sticky collapse proved in `KovaMetatheory.lean` |
| Memory & Stack (`ALLOCA`, `DYN_ALLOCA`, `LOAD`, `STORE`, `GEP`, `MEMCPY` via intrin) | FULL | FULL | FULL | FULL | FULL | Signed narrow loads (`MIR_MEM_SEXT`) + full disp range verified |
| Atomics (`ATOMIC_LOAD`, `ATOMIC_STORE`, `ATOMIC_RMW`, `ATOMIC_CAS`, `BARRIER`) | FULL | FULL | FULL | FULL | FULL | Single-thread Wasm linear memory semantics; native LOCK/LL-SC/LSE |
| Control Flow (`BR`, `COND_BR`, `SWITCH`, `RET`, `CALL`, `CALL_INDIRECT`, `TAIL_CALL`, `SELECT`, `TRAP`) | FULL | FULL | FULL | FULL | FULL | Wasm structured Ramsey relooper + `0x12`/`0x13` tail calls |
| Structured Contracts (`ASSUME`, `ASSERT`, `V128_*` via intrin/autovec) | FULL | FULL | FULL | FULL | FULL | |
| Target-Specific Ops (`OP_TARGET_OP`) | FULL (AArch64) | FULL (x86_64) | FULL (x86_32) | FULL (RV64) | Portable + **NA** (native kernel ops fail closed) | Target-foreign op names ALWAYS fail closed with `Err` |

---

## 3. Intentionally Non-Applicable / Target-Specific Operations (100% Honest Fail-Closed Policy)

Kova NEVER silently drops or emits garbage bytes for ISA-specific features absent on a target:

1. **Architecture-Private System Instructions (`OP_TARGET_OP`)**:
   - `x86_64` / `x86_32` privileged ops (`x64.cpuid`, `x64.rdtsc`, `x64.in*`, `x64.out*`, `x64.cr*`, `x64.msr*`, `x64.lgdt`/`lidt`/`ltr`/`invlpg`/`iret*`/`syscall`/`sysret`) fail closed with `Err` on `aarch64`, `riscv64`, and `wasm32`.
   - `aarch64` privileged ops (`a64.dmb_sy`, `a64.dsb_*`, `a64.eret`, `a64.svc`/`hvc`/`smc`, `a64.tlbi_*`, `a64.mrs:*`/`msr:*`) fail closed with `Err` on `x86_64`, `x86_32`, `riscv64`, and `wasm32`.
   - `riscv64` privileged ops (`rv.ecall`, `rv.ebreak`, `rv.sret`, `rv.mret`, `rv.fence_i`, `rv.sfence_vma`, `rv.csrr:*`/`csrw:*`) fail closed with `Err` on `aarch64`, `x86_64`, `x86_32`, and `wasm32`.
   - `wasm32` accepts only portable zero-privilege ops (`asm:nop`, `asm:fence`, `asm:dmb`, `asm:mfence`, `asm:isb`, `asm:pause`, `asm:yield`, `cpu.detect_feats`); every native OS/privileged `target_op` fails closed with `Err`.
2. **Hardware Crypto / Vendor Extensions**:
   - Hardware `INTRIN_AES_ENC`/`DEC`/`IMC`, `INTRIN_PCLMUL`, `INTRIN_CRC32C`, `INTRIN_SHA256*`, AVX2/SVE/RVV vector ops require the corresponding target feature flag (`FEAT_AES`, `FEAT_CRC32`, `FEAT_AVX2`, `FEAT_SVE`, `FEAT_RVV`) or fail closed (`Err`) when invoked on targets without hardware support; scalar/portable intrinsics (`CLZ`/`CTZ`/`POPCNT`/`BSWAP`/`BITREV`/`ROTL`/`ROTR`/`SAT_*`/`BF16`/`F16`) lower via verified bit-exact software fallbacks when hardware extensions (`BMI1`/`Zbb`) are absent.
3. **Sandboxed Hardware Counters on `wasm32`**:
   - `INTRIN_CYCLE_COUNTER` lowers cleanly on `wasm32` returning deterministic `0` (Wasm 2.0 core sandbox exposes no hardware cycle counter).
4. **Text Assembly (`mod_asm`) on `wasm32`**:
   - `wasm32` is a structured binary bytecode target (not a native register ISA); `mod_asm` supports `aarch64`, `x86_64`, `x86_32`, `riscv64`, `riscv32`, and `arm32`.

---

## 4. Machine-Checked Formal Proof Artifacts Added (FTDD Steps 1–4)

### Formal Proofs (`0 sorry`, standard Lean 4 axioms only)
- [`proofs/lean4/KovaMetatheory.lean`](../proofs/lean4/KovaMetatheory.lean):
  - `isa_audit_sext_i1_exact` — 64-bit & 32-bit exact `i1` sign extension (`0 -> 0`, `1 -> -1`).
  - `isa_audit_narrow_ovf_sext_iff` — narrow signed `i8`/`i16`/`i32` overflow iff `sext_bw(wide) != wide`.
  - `x86_32_fptoui_reg_plan_disjoint` — pairwise disjointness of `(rn_x, thr, tmp)` across all 8 XMM regs (pinned in `verify/pins.txt` to `backend/codegen/emit_clobber_x86_32.taut::x86_32_fptoui_reg_plan`).
  - `isa_audit_spill_slot_width_sound` — `REG_CLASS_FPR` always gets `>= 8B` and `REG_CLASS_VEC` always gets `16B` even when `word_bytes == 4` (pinned in `verify/pins.txt` to `backend/codegen/regalloc_liveness.taut::ra_spill_slot_byte_width`), eliminating silent 4-byte `f64` spill truncation on 32-bit SSE2/VFP/RV32D targets!
  - `rv_memmove_branch_targets_exact` — exact PC branch targets for RV `INTRIN_MEMMOVE` (`+40` backward init vs `+36` exit).
  - `rv64_shift_imm_width_exact` — RV64 64-bit (`0..63`) vs 32-bit (`0..31`) immediate shift mask preservation.
  - `soft64_u64_to_f32_sticky_collapse_sound` — exact `f64` representability (`n' / 2^11 < 2^53`) and round-to-nearest-even preservation for `u64 -> f32` sticky-bit collapse.
- [`proofs/lean4/KovaWasmMetatheory.lean`](../proofs/lean4/KovaWasmMetatheory.lean):
  - `wasm_fcmp_one_ordered_nan_false` — ordered `FCMP_ONE` (`(a < b) || (a > b)`) returns `false` on NaN (`unordered`).
  - `wasm_neg_ovf_exact` — exact `OP_NEG` `FLAG_OVF` trap iff `x == INT_MIN`.
- **Always-On Track-C `x86_32` Verifier**: [`backend/codegen/emit_clobber_x86_32.taut`](../backend/codegen/emit_clobber_x86_32.taut) decodes every emitted 32-bit non-REX x86+SSE2 instruction slice, verifying write containment, RAW input preservation, and net `ESP` balance (`0` on exit).

### FTDD Step 4 Reflection (Root Causes & Systemic Prevention)
1. **Why prior formal layers missed these defects**:
   - `x86_32` lacked a Track-C post-emit verifier, allowing the `xmm7` scratch alias in `M_FPTOUI` and bit-packed `M_ICMP_SET`/`M_TRUNC` field-decode bugs to pass silently.
   - `riscv64` `INTRIN_MEMMOVE` hard-coded a byte branch offset (`+36`) without a verified PC layout theorem or overlapping `src < dst` differential test.
   - Narrow integer (`i1`/`i8`/`i16`) corner cases (`sext i1`, `bswap i8`, narrow `*.ovf`, `sat_*_s` bounds, narrow `<32b` bitops/shifts) fell through 32/64-bit default paths because prior tests focused on `i32`/`i64`.
   - `wasm32` `FCMP_ONE` reused Wasm `f*.ne` (unordered-true!) instead of `(lt | gt)`, and `OP_TARGET_OP` / scalar intrinsics lacked a completeness matrix test across all 5 targets.
2. **Invariants killing each bug class permanently**:
   - Always-on Track-C post-emit verification across **all 4 native architectures** (`aarch64`, `x86_64`, `x86_32`, `riscv64`) + `wasm-tools validate` on `wasm32`.
   - Pinned `x86_32_fptoui_reg_plan` + Lean 4 narrow-overflow, `sext i1`, shift-width, sticky-collapse, `FCMP_ONE`, and RV `memmove` PC-layout theorems (`verify/pins.txt`).
   - Permanent 5-arch `-O0`/`-O2` + live differential + fail-closed negative-control audit gate (`isa_completeness_audit_test.taut`).
