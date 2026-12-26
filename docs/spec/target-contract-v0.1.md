# Kova Target Contract v0.1（`KISA` / `KABI` / `KISLE` / `.ktpk v4`）

> **版本**：`v0.1`（对齐 `kova 1.3.4`，线缆契约版本 `KTPK_CONTRACT_VERSION = 4`）
> **定义位置**：[target/pack.taut](../../target/pack.taut)
> **目标**：将 Kova 优化器与目标硬件完全解耦，使 `aarch64`、`x86_64`、`riscv32/64gc`、`xtensa-esp32s3`、`wasm32` 及未来树外硬件均通过**版本化、可自检数据表（`.ktpk`）**驱动同一套后端管线。

---

## 1. `.ktpk v4` 目标包二进制结构

- **Magic**：`0x4B50544B`（`"KTPK"` LE）
- **Contract Version**：`u32 = 4`（Fail-Closed 校验，不兼容版本拒绝加载）
- **核心组成部分**：
  1. **Manifest**：目标名、指针位宽、字节序（`ENDIAN_LITTLE` / `ENDIAN_BIG`）、最小指令对齐与代码尺寸。
  2. **`TargetCaps`（128-bit 能力位掩码 `feat_lo` + `feat_hi`）**：
     - 基础能力：`FEAT_MUL/SDIV/UDIV/REM/OVF_FLAGS/CMOV/BARRIER`、`FEAT_IN_ORDER`（驱动顺序核 Pre-RA 调度）
     - SIMD 与扩展指令族：`FEAT_SIMD128`、`FEAT_LSE`、`FEAT_RVC`、`FEAT_ZBA/ZBB/ZBS/RVV`、`FEAT_FMA`、`FEAT_BMI1/BMI2`、`FEAT_SSE42/AVX2/AVX512`、`FEAT_AES/CLMUL/SHA256/CRC32/DOTPROD`、`FEAT_HWLOOP/DENSITY/MAC16/ESP_PIE`、`FEAT_FP16/BF16`、`FEAT_SVE`
     - 非标准硬件约束：`iram_min_access_bytes`、`flash_readonly`、`literal_pool_dir`（如 Xtensa 后向 `L32R`）、`window_stride`（如 Xtensa 窗口步长 4/8/12）。
  3. **`AbiSpec`（4 类统一寄存器空间）**：
     - 寄存器编码空间：`GPR`（`0..63`）、`FPR / VEC`（`FPR_REG_BASE = 64..127`）、预留谓词寄存器（`PRED_REG_BASE = 128..159`）
     - 角色池：`arg_regs`、`ret_regs`、`alloc_regs`、`callee_saved_regs`、`fp_alloc_regs`、`ctx_regs`（支持 `ctx(0..3)`）、`pinned_regs`、`reserved_regs`（如 Apple/Windows `x18`）
     - 帧规则：`sp_reg`、`fp_reg`、`lr_reg`、`scratch0/1`、`zero_reg`、`stack_align`、`callee_pops_stack`。
  4. **`IselRuleTable`（KISLE 声明式选指表）**：按优先级降序确定性匹配，叠加 Overlay 时逆序覆盖基础规则，零手写分叉。
  5. **`EncodingTable` 与 `CiscEncDesc`（定长 + 变长指令编码表）**：
     - 定长 RISC（AArch64 / RISC-V / Xtensa）：`InstEncodingDesc`（支持 `ENC_FMT_3REG/2REG/4REG/FP/VEC/CUSTOM`）+ `pack_bits[UInt32/UInt16]`；
     - 变长 CISC（x86_64）：`CiscEncDesc` 声明式前缀/VEX/opcode/ModRM 表（覆盖 SSE4.2 / AVX2 / FMA3 / BMI2 / AES-NI / PCLMULQDQ / SHA-NI / CRC32C）。

---

## 2. 统一 MIR（Target-Neutral Machine IR）

所有物理架构共用同一套紧凑平坦结构 `MirInst`（`@derive(FromRepr, Name) @ffi.repr(UInt8) MirOp`）：

- **数据搬运与框架**：`M_NOP`、`M_MOV_IMM`、`M_COPY`、`M_SPILL`、`M_RELOAD`、`M_SLOT_ADDR`
- **整数与融合算术**：`M_ADD/SUB/MUL/SDIV/UDIV/NEG`、`M_ADD_IMM/SUB_IMM`、`M_ADD_OVF/SUB_OVF/MUL_OVF/NEG_OVF`、`M_ADD_OVF_IMM/SUB_OVF_IMM`、`M_MADD`、`M_ADD_SHL/SUB_SHL`、`M_AND/OR/XOR/SHL/LSHR/ASHR`
- **比较/条件与类型转换**：`M_ICMP_SET`、`M_SELECT`、`M_CMP_BR`、`M_ZEXT/SEXT/TRUNC`
- **访存与原子**：`M_LOAD/STORE`、`M_LOAD_IDX/STORE_IDX`（基址+变址融合）、`M_BARRIER`、`M_ATOMIC_*`
- **浮点、向量与原语**：`M_FADD/FSUB/FMUL/FDIV/FMADD/FCMP`、`M_VEC_*`、`M_INTRIN`、`M_TARGET_OP`
- **控制流与调用**：`M_CALL`、`M_CALL_INDIRECT`、`M_TAILCALL`、`M_JMP`、`M_BR_NZ`、`M_SWITCH`、`M_RET`、`M_TRAP`

---

## 3. 逐层形式化契约门禁（6 重防线）

1. **Pack Self-Verification (`verify_target_pack`)**：验证寄存器集合无越界/冲突、所有指令操作数位域两两无重叠（`0 bitfield overlaps`）。
2. **Independent Lean 4 Encoder & Prover Audit (`tools/kova_scripts/verify_lean4.taut`)**：全 5 架构编码器与规则证明器共 **`1,744 / 1,744`** 条定理经独立 Lean 4 内核机检通过（`0 sorry`）。
3. **Post-Legalize Legality Gate (`verify_legalized`)**：断言 LIR 中零残余非法操作/位宽。
4. **Post-RA Symbolic Value-Flow Verifier (`backend/codegen/post_ra_verify.taut`)**：独立 $O(N)$ Kildall 符号数据流检验物理寄存器、溢出槽与跨调用保存不变式。
5. **Post-Emit Branch/Reloc Bounds Verifier**：硬校验分支/重定位偏移无静默截断，并验证动态加载 `--target-pack` 与内置后端 SHA-256 比特一致。
6. **6-Engine Differential Conformance Kit (`kova tck`)**：同源程序在 KIR Golden Oracle、优化后 Oracle、原生 AArch64 `MAP_JIT` 与 x86_64/RV32/Xtensa 位级模拟器上逐比特一致。
