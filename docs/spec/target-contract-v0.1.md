# Kova Target Contract v0.1（`KISA` / `KABI` / `KISLE` / `.ktpk`）

> **版本**：`v0.1`（Phase 2 冻结基线）
> **目标**：严格解耦 Kova 核心编译器与目标硬件架构，确保任意硬件（`aarch64`、`riscv32/64`、`xtensa-esp32`、`x86_64`、定制 NPU/MCU）均以**版本化、自包含数据表（`.ktpk`）**驱动同一套后端管线，无需修改核心代码。

---

## 1. `.ktpk` 目标包二进制结构（Target Pack v1）

- **Magic**：`0x4B50544B`（`"KTPK"` LE）
- **Contract Version**：`u32 = 1`（语义化契约版本，不兼容时 Fail-Closed 拒绝加载）
- **组成部分**：
  1. `manifest`：目标名（如 `aarch64-macos`、`xtensa-esp32s3`）、指针位宽、字节序、指令最小对齐、代码字节尺寸。
  2. `TargetCaps`（能力向量，驱动 Layer 2 Core Legalizer）：
     - `legal_int_mask`：原生合法整数位宽位图（bit0=`i1`, bit1=`i8`, bit2=`i16`, bit3=`i32`, bit4=`i64`）
     - `has_mul` / `has_sdiv` / `has_udiv` / `has_rem` / `has_ovf_flags` / `has_cmov` / `has_barrier`
     - `iram_min_access_bytes` / `flash_readonly`（地址空间硬件约束）
     - `literal_pool_dir`（0=无, 1=后向如 Xtensa `L32R`, 2=双向如 ARM Thumb）与 `literal_pool_max_range`
     - `window_stride`（0=平坦寄存器机, 4/8/12=窗口寄存器步长如 Xtensa）
  3. `AbiSpec`（驱动 Layer 0 `Kova-ABI` 与 Layer 3 寄存器分配/帧布局）：
     - `arg_regs: List[Int32]`（按序整型参数寄存器列表，如 AArch64 `[x0..x7]`）
     - `ret_regs: List[Int32]`（多值返回寄存器列表，如 AArch64 `[x0..x7]`）
     - `alloc_regs: List[Int32]`（通用可分配物理寄存器池，按 caller-saved 优先）
     - `callee_saved_regs: List[Int32]`（被调者保存寄存器池）
     - `sp_reg`, `fp_reg`, `lr_reg`, `scratch0_reg`, `scratch1_reg`, `zero_reg`（`-1` 表示无零寄存器）
     - `stack_align`（如 16 字节）、`callee_pops_stack`（支持 Windows `stdcall`）
  4. `IselRuleTable`（驱动 Layer 3A 声明式 KISLE 选指引擎）：
     - 每条规则 `(kir_op, flag_mask, pat_kind, imm_lo, imm_hi, priority, mir_op, cost_latency, cost_size)`；
     - 选指器按 `priority` 降序确定性匹配，彻底消除手写 `switch/if` 选指代码。
  5. `EncodingTable`（驱动 Layer 4 编码器与打包期无重叠/往返校验）：
     - 每条机器指令声明 `(mir_op, byte_size, fixed_bits, rd_shift, rd_width, rn_shift, rn_width, rm_shift, rm_width, imm_shift, imm_width)`；
     - 打包期自检 `verify_pack_encodings` 静态断言同一条指令内所有操作数位域与固定位图 **两两按位与为 0（零位域重叠）**！

---

## 2. 统一 MIR 抽象操作码（Target-Neutral Virtual/Physical Machine IR）

MIR 在所有物理架构间共享同一套紧凑 20 字节平坦结构 `MirInst`，寄存器分配前操作数为虚拟寄存器（`vreg >= 0`），分配后全部收敛为目标物理寄存器编号（`preg >= 0`）或栈槽偏移：

- `M_NOP`, `M_MOV_IMM`, `M_COPY`, `M_SPILL`, `M_RELOAD`
- `M_ADD`, `M_ADD_IMM`, `M_ADD_OVF`, `M_SUB`, `M_SUB_IMM`, `M_SUB_OVF`, `M_MUL`, `M_MUL_OVF`, `M_SDIV`, `M_UDIV`, `M_NEG`, `M_NEG_OVF`
- `M_AND`, `M_OR`, `M_XOR`, `M_SHL`, `M_LSHR`, `M_ASHR`
- `M_ICMP_SET`（`cmp + cset`）, `M_SELECT`（`cmp + csel`）
- `M_ZEXT`, `M_SEXT`, `M_TRUNC`
- `M_SLOT_ADDR`（`fp + slot_offset`）, `M_LOAD`, `M_STORE`, `M_BARRIER`
- `M_CALL`, `M_TAILCALL`, `M_JMP`, `M_BR_NZ`, `M_RET`, `M_TRAP`

---

## 3. 逐层形式化契约门禁（Phase 2 已落地校验点）

1. **Pack Self-Verification (`verify_target_pack`)**：验证寄存器集合无非法越界、scratch 寄存器不与参数/帧寄存器冲突、所有指令位域互不重叠。
2. **Post-Legalize Legality Gate (`verify_legalized`)**：断言 LIR 输出中零残余目标非法操作（例如 AArch64 下零 `OP_SREM`/`OP_UREM`）。
3. **Post-RA Symbolic Value-Flow Verifier (`verify_post_ra`)**：在寄存器分配后独立线性校验零未分配虚拟寄存器、所有物理寄存器与溢出槽偏移合法、且所有指令操作数满足物理定值-使用不变量。
4. **Post-Emit Branch/Reloc Bounds Verifier**：发射机器码回填分支偏移时硬校验所有 `imm19`/`imm26` 精确落入目标位域无截断。
5. **Differential Oracle (`KIR Reference Interpreter == Native AArch64 Execution`)**：同源程序在 Phase 1 黄金解释器与原生硬件上逐比特比对返回值与溢出 Trap 行为。
