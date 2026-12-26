# 11. 指令集扩展、便携原语与正交 ABI / 寄存器控制架构

> **目标**：在不引入 LLVM 式「数万个硬编码架构 intrinsic + 双指令选择管线 + 组合爆炸调用约定」的前提下，为 Kova 的全部目标架构（AArch64 / x86_64 / RISC-V 64&32 / Xtensa + 未来树外 `.ktpk`）提供**完整现代指令集扩展（SIMD / 密码学 / 位操作 / AI 加速）、便携语义原语、正交寄存器保护与上下文固定寄存器能力**，并保持 100% 纯 Taut 与逐层形式化可验证性（含 Lean 4 位域机检）。

---

## 一、核心设计原则（避免重蹈 LLVM 臃肿覆辙）

1. **语义归核，编码入表**：核心 IR 只表达跨架构通用语义（`OP_INTRIN` / 便携向量 / 密码学原语），所有硬件特有指令走数据表驱动编码引擎（`KTPK v4`）与 `OP_TARGET_OP` 逃生舱，绝不为单架构指令污染核心 `KirOp` 或 `MirOp`。
2. **IR 100% 目标无关**：无论是多上下文参数 `ctx(0..3)`、全局钉死寄存器 `pinned(0..1)`，还是 `intrin.*`，`.kir` 中绝不硬编码物理寄存器名（如 `x20`/`r13`/`x28`），全部经由 `TargetPack.abi` 映射并由 `verify_target_pack` 静态检验。
3. **ABI 维度正交分解**：将「参数/返回值/栈布局（`CallConv`）」、「被调寄存器保护级别（`PreserveMode`）」、「固定上下文参数槽（`ctx(k)`）」与「模块级保留寄存器（`pinned_regs` / `reserved_regs`）」彻底解耦，避免调用约定枚举组合爆炸。
4. **16 字节 `InstData` 与紧凑 `MirOp` 红线**：`InstData` 保持严格 16 字节定长；`MirOp`（`@ffi.repr(UInt8)`）长期控制在 `<= 128`，扩展编码通过 `M_INTRIN` / `M_EXT_OP` + `aux0 = ext_op_id (u16)` 索引数据表，杜绝操作码天花板问题。
5. **所有新增位域编码必须形式化闭环**：每一条新增的 RISC / CISC 扩展指令编码必须通过 Taut L0 `BvBoundsUnsat` 与 Lean 4 独立内核机检（`tools/kova_scripts/verify_lean4.taut` / `kova_scripts verify-lean4`，`0 sorry`）。

---

## 二、四层指令集扩展与便携原语体系（4-Tier ISA Extension Model）

```text
┌──────────────────────────────────────────────────────────────────────┐
│ Tier 1 · 便携核心语义原语 (`OP_INTRIN`, ~25 项)                         │
│   memcpy/memmove/memset/memcmp/prefetch · clz/ctz/popcnt/bswap/rot   │
│   umulh/smulh/sat_add/sub · fma/sqrt/floor/ceil/fmin/fmax            │
│   trap/assume/pinned_get/pinned_set/pause/cycle_counter              │
│   → Core Legalizer 提供全架构纯 IR 回退，100% 可移植                    │
├──────────────────────────────────────────────────────────────────────┤
│ Tier 2 · 便携向量 (`REG_CLASS_VEC`: v128/v256) & 跨架构密码学原语       │
│   v128 算术/通道/混洗/对齐访存 · AES/CLMUL/SHA256/CRC32                │
│   → 映射至 NEON/Crypto · SSE4.2/AVX2/AES-NI/SHA · RVV/Zkn · ESP-PIE  │
├──────────────────────────────────────────────────────────────────────┤
│ Tier 3 · 数据驱动编码引擎 v2 (`KTPK v4` + 128-bit `feat_lo/feat_hi`)   │
│   RISC 6 模板 (RRR/RR/RRI/RRRR/VVV/VVI) + x86 12B CISC (REX/VEX/EVEX)│
│   → 统一 `M_INTRIN` / `M_EXT_OP` 查表发射 + Lean 4 位域零重叠机检       │
├──────────────────────────────────────────────────────────────────────┤
│ Tier 4 · 架构逃生舱 (`OP_TARGET_OP`) + 运行时多版本分派 (`@target_dispatch`)│
│   零核心 IR 膨胀支持专有扩展（AVX-512/SVE2/PAC/MTE/ESP-PIE 定制 MAC）  │
│   → 运行时 CPUID / AT_HWCAP / sysctl 缓存探测 + 静态 Overlay 组合       │
└──────────────────────────────────────────────────────────────────────┘
```

### 2.1 Tier 1：`OP_INTRIN` 便携语义原语清单
所有 Tier 1 原语在 `InstData`（16B）中编码为：`op = OP_INTRIN`，`extra = IntrinId (u16)`，`arg0 = arg_pool_start`，`arg1 = arg_count`。

| 分类 | 原语 ID | 典型硬件映射（缺失时 Core Legalizer 自动展开） |
| :--- | :--- | :--- |
| **块内存** | `memcpy` / `memmove` / `memset` / `memcmp` / `prefetch` | 小常量尺寸内联为宽加载/存储（`LDP/STP`、`MOVDQU`、`REP MOVSB`/`PRFM`/`PREFETCHT0`）；大尺寸降级为 `kova-builtins` 或 libc |
| **位操作与窄/宽整数** | `clz` / `ctz` / `popcnt` / `bitrev` / `bswap` / `rotl` / `rotr` | AArch64 `CLZ/RBIT/CNT/REV/ROR` · x86_64 `LZCNT/TZCNT/POPCNT/BSWAP/ROL/ROR` · RV `+zbb` (`CLZ/CTZ/CPOP/REV8/ROL/ROR`) · Xtensa `NSAU` |
| **高半乘与饱和算术** | `umulh` / `smulh` / `add_carry` / `sub_borrow` / `smin` / `smax` / `umin` / `umax` / `abs` / `sat_add` / `sat_sub` | AArch64 `UMULH/SMULH/ADDS+ADC` · x86_64 `MUL/IMUL/ADC` · RV `MULHU/MULH` · 饱和算术/条件选择 |
| **浮点标准原语** | `fma` / `sqrt` / `fabs` / `copysign` / `floor` / `ceil` / `trunc` / `rint` / `fmin` / `fmax` | AArch64 `FMADD/FSQRT/FRINTM/FRINTP/FMINNM` · x86_64 `VFMADD*/SQRTSD/ROUNDSD/MINSD` · RV `FMADD.D/FSQRT.D/FMIN.D` |
| **运行时/契约原语** | `assume` / `pinned_get` / `pinned_set` / `pause` / `cycle_counter` / `trap` | `assume` 供 `aegraph`/`mem_opt` 吸收后零成本擦除；`pause` → `YIELD`/`PAUSE`；`cycle_counter` → `CNTVCT_EL0`/`RDTSC`/`RDCYCLE` |

### 2.2 Tier 2：便携固定宽度向量与跨架构密码学
- **向量类型与寄存器类**：完善 `TY_V128`（预留 `TY_V256`）与 `REG_CLASS_VEC`，支持 `i8x16`/`i16x8`/`i32x4`/`i64x2`/`f32x4`/`f64x2` 的 `splat`/`add`/`sub`/`mul`/`fma`/`and`/`or`/`xor`/`shl`/`shr`/`cmp`/`select`/`shuffle`/`extract`/`insert`/`load`/`store`。
- **跨架构密码学语义原语**：
  - AES：`aes_enc` / `aes_enc_last` / `aes_dec` / `aes_dec_last` / `aes_imc`（AArch64 `AESE+AESMC` / x86_64 `AESENC` / RV64 `Zkn` `AES64ESM`）；
  - 无进位乘（GHASH / CRC）：`clmul_lo` / `clmul_hi`（AArch64 `PMULL`/`PMULL2` / x86_64 `PCLMULQDQ` / RV `Zbkc` `CLMUL`/`CLMULH`）；
  - 哈希与校验：`sha256_rnd` / `sha256_msg1` / `sha256_msg2` / `crc32_u8` / `crc32_u32` / `crc32_u64`。
- **关键约束**：密码学原语若目标未开启对应 `FEAT_*` 位，由前端选择 `@target_dispatch` 回退至便携纯软件路径，或由 Legalizer Fail-Closed 拦截（不静默生成慢速错误语义）。

### 2.3 Tier 3：数据驱动编码引擎 v2（`KTPK v4`）
- **128 位硬件特性掩码**：将 `TargetCaps.feat_bits` 升级为 `feat_lo: Int`（低 64 位：通用基础能力 + 跨架构扩展位）+ `feat_hi: Int`（高 64 位：各架构专属扩展域，按 `arch_id` 解释），同时删除 `TargetCaps` / `TargetOverlay` 中与低 7 位重复的 `has_mul..has_barrier` 字段。
- **双家族紧凑编码描述子**（`KTPK_CONTRACT_VERSION: 3 -> 4`）：
  - **RISC 描述子**：支持最多 4 寄存器槽（`rd/rn/rm/ra`，覆盖 `FMADD`/`MADD`/`CSINC`/`EXT`）、立即数位域、宽度/向量形状过滤与 `feat_req`；
  - **x86 紧凑 CISC 描述子**：`legacy_pfx` / `opcode_map`（`0F` / `0F38` / `0F3A` / VEX / EVEX）/ `opcode` / `rex_w_l` / `modrm_form` / `feat_req`，使 SSE4.2 / AVX2 / BMI1+2 / AES-NI / SHA 等上百条指令用纯数据表生成，无需手写上千行字节拼装代码。

### 2.4 Tier 4：`OP_TARGET_OP` 与 `@target_dispatch`
- `OP_TARGET_OP`：`extra = target_op_sym_idx (u16)`，`arg0 = arg_pool_start`，`arg1 = arg_count`。优化器将其视为保守黑盒（可选标注 `.readonly` / `.pure`），由目标 `.ktpk` 查表直降，支持任意厂商定制指令零核心改动接入。
- `@target_dispatch`：声明同一接口的多架构特化实现（如 `base` / `+avx2+aes` / `+neon+crypto`），启动时经 `CPUID` / `getauxval(AT_HWCAP)` / `sysctlbyname` 一次性解析并写入静态函数指针槽（或 ELF `STT_GNU_IFUNC`），实现单二进制自动吃满宿主 CPU 扩展指令。

---

## 三、正交 ABI 与寄存器控制模型

传统编译器把调用约定揉成单一枚举（如 LLVM `preserve_mostcc` 隐式绑定平台 C ABI），导致 `win64 + preserve_most`、`fast + preserve_most` 等组合无法表达。Kova 将调用与寄存器策略分解为 **四个严格正交的维度**：

### 3.1 维度一：参数 / 返回值 / 栈布局（`CallConv`）
仅描述参数传递顺序、返回值通道、栈对齐与清理责任（[ir/types.taut](../ir/types.taut)）：
- `cc(fast)` / `cc(c)` / `cc(sysv)` / `cc(win64)` / `cc(stdcall)` / `cc(tailcc)` / `cc(interrupt)`

### 3.2 维度二：正交寄存器保护级别（`PreserveMode`，存放在 `KirFunc.sym_flags` 2 bit）
描述被调函数额外承诺保护的寄存器集合，**可与 `cc(c)` / `cc(sysv)` / `cc(win64)` / `cc(fast)` 自由组合**：

| 语法 | 语义 | 典型场景 |
| :--- | :--- | :--- |
| *(省略)* `PreserveMode.None` | 按 `CallConv` 默认 callee-saved 集合保存 | 普通函数 |
| `preserve(most)` | 在 `CallConv` 参数/返回值/栈规则完全不变的基础上，被调函数额外保存几乎所有通用寄存器（GPR，排除返回值与平台链接器跳板寄存器如 AArch64 `x16/x17`、x86_64 `r11`） | 热循环调用冷慢路径：`taut_rc_dec_slow`、`list_grow`、`gc_write_barrier`、溢出/越界 trap |
| `preserve(all)` | 除 GPR 外，额外保存所有 FPR/VEC 寄存器 | 极冷路径、硬件中断辅助桩、零干扰探针/插桩回调 |

**与 `cc(c)` 同时使用的完整 ABI 规则**：
1. **合法组合**：`cc(c) preserve(most)`、`cc(win64) preserve(most)`、`cc(sysv) preserve(most)`、`cc(fast) preserve(most/all)` 全部合法；
2. **双向互操作契约**：
   - **普通 C 调用者 → Kova `cc(c) preserve(most)` 被调函数**：**100% 向上安全兼容**（参数/返回值/32B Win64 shadow space 完全遵循平台 C ABI，被调者只是比 C 要求保存了*更多*寄存器）；
   - **Kova 调用者 → `extern fn @helper(...) cc(c) preserve(most)`**：外部 C 实现**必须**同样使用 `__attribute__((preserve_most))` 编译（或手写汇编/Kova 实现），为此 Kova `AbiSpec.preserve_most_saved_regs` 与 Clang/LLVM 各平台 `CSR_*_PreserveMost` 二进制对齐（AArch64 保存 `x9..x15` + `x19..x28`，不保存 `x16/x17` 与 `x18`；x86_64 SysV 保存 `rcx/rdx/rsi/rdi/r8..r10` + 标准 callee-saved，不保存 `rax`/`r11`）；
3. **Fail-Closed 门禁**：
   - `cc(tailcc)` 与 `preserve(most)` / `preserve(all)` 互斥（尾调用无 epilogue 可恢复额外寄存器），`verify_kir` 静态拒绝；
   - `cc(interrupt)` 内隐含全寄存器保护（等价 `preserve(all)`）。

### 3.3 维度三：多固定上下文参数（`ctx(0..3)` — 广义 `swiftself` / `swifterror` / `nest`）
- **KIR 语法**：写在函数签名参数/返回值及入口块参数上（同样支持 `extern fn` 与 `call_indirect`）：
  ```kir
  fn @vec_push(ctx(0) ptr, i64) -> (i64, ctx(1) ptr) cc(fast) {
  entry(noalias ctx(0) ptr %self, i64 %val):
      ...
      %res, %err = call.(i64, ptr) @vec_grow_cold(%self, %val)
      ret %res, %err
  }
  extern fn @vec_grow_cold(ctx(0) ptr, i64) -> (i64, ctx(1) ptr) cc(c) preserve(most)
  ```
- **核心优势**：
  - 纯 SSA 值：完整参与内联（内联后自动消除）、GVN、DCE、`noalias` 别名分析；
  - 结合 Kova 原生多返回值，彻底取代 LLVM 畸形的 `ptr swifterror` 二级指针特判；
  - `AbiSpec.ctx_regs` 全部选自 C ABI callee-saved 池，跨 C 函数调用与链式方法调用 **0 次 spill、0 条额外 `mov`**：

| 架构 | `ctx(0..3)` 映射 | `pinned(0..1)` 映射 | 约束校验 |
| :--- | :--- | :--- | :--- |
| **AArch64** | `x20, x21, x22, x23` | `x28, x27` | 均为 callee-saved，且与 `x18`/scratch/arg 两两不相交 |
| **x86_64 (SysV/Win64)** | `r13, r12, r14, r15` | `r15, r14`（启用 `pinned_regs N` 时自动缩小可用 `ctx` 上界并由 `verify_kir` Fail-Closed 校验） | `ctx_regs[0..<used_ctx] ∩ pinned_regs[0..<N] == ∅` |
| **RISC-V 64 / 32** | `s2, s3, s4, s5` | `s11, s10` | 全为 callee-saved，避开 `gp/tp/fp/ra` |
| **Xtensa** | `a12, a13` | `a15` | 超出架构槽数时 `verify_kir` 显式报错 |

### 3.4 维度四：预留寄存器（被动保护 `--reserve-reg` + 主动全局钉死 `pinned_regs N`）
1. **被动保护（内核/嵌入式 `-ffixed-*`）**：
   - 通过 CLI `--reserve-reg <reg>` 或 `TargetOverlay.extra_reserved_regs` 声明，不污染 IR；
   - `apply_overlay` 将其从 `alloc_regs` 与 `callee_saved_regs` 中剔除，`post_ra_verify` 强断言全函数零读写。
2. **主动全局钉死（运行时全局上下文：Go `g` / Taut `TautM*` / V8 `root`）**：
   - `.kir` 模块头声明：`pinned_regs 1`（目标无关逻辑槽位 `0..N-1`）；
   - 函数体内使用 Tier 1 原语读写：
     ```kir
     module "taut_runtime"
     pinned_regs 1

     fn @alloc_fast(i64) -> (ptr) cc(fast) {
     entry(i64 %n):
         %m = intrin.pinned_get.ptr 0
         ...
     }

     fn @switch_worker(ptr) -> () cc(fast) {
     entry(ptr %next_m):
         intrin.pinned_set 0, %next_m
         ret
     }
     ```
   - **关键 ABI 闭环**：
     - 本模块内，`pinned_regs[0..<N]` 被移出 `alloc_regs` **与本地 `callee_saved_regs`**（本模块 prologue/epilogue 绝不保存/覆写它，确保 `pinned_set` 修改跨返回生效）；
     - 跨未重编译第三方 C 库回调时，由于所选物理寄存器在标准 C ABI 中属于 callee-saved，第三方 C 库会自动保存并原样维持它，回调回到本模块时值依然准确无损；
     - `intrin.pinned_get` 默认 `readonly`（可 CSE / LICM 外提），`intrin.pinned_set` 作为写屏障阻止跨点合并；
     - `post_ra_verify` 强断言：除 `M_PINNED_SET` 外，函数内任何指令均不得写 `reserved_regs` / `pinned_regs`。

---

## 四、其他高 ROI LLVM 能力补齐与明确非目标

### 4.1 纳入设计的高价值机制
- **第一梯队（纳入 Phase 0–E 主线）**：
  1. **RA Fixed-Reg 干扰区间释放全部 `arg_regs`**：打破现有 `regalloc.taut` 全局排除 `is_arg_or_ret_reg` 的限制（x86_64 可用 GPR 池从 5 扩至 13，AArch64 叶子函数免 push/pop 并释放完整 SIMD 池），由 Track C `post_ra_verify` 强校验。
  2. **数据段符号重定位（`DataBlob.relocs: List[DataReloc]`）**：支持 vtable、静态函数指针表、包含指针的 `.rodata`/`.data` 结构体与 `.init_array` 构造器表。
  3. **C 可变参数调用（`varargs`）与复合体按值 C ABI**：精确处理 macOS ARM64 栈传可变参、Linux x86_64 SysV `al = #xmm`、AArch64 HFA（`s0..s3`）与 x86_64 SysV 8-byte `INTEGER`/`SSE` 分类。
  4. **Windows `>= 4KB` 栈探测（`__chkstk` 无 CRT 内联循环探针）**：避免 Windows Guard Page 越页触发 `STATUS_STACK_OVERFLOW`。
  5. **中端核心优化补齐**：支配树跨块 `mem_opt`、自底向上 `InferAttrs`（自动推导 `readonly`/`noalias`/`no_trap`）、计数循环自动向量化（`i32`/`i64`/`f32`/`f64` → `v128`）、CVP/VRP（配合 `intrin.assume` 消检查）、尾递归转循环（TRE）与跨 `.kbc` 内存 LTO。
  6. **原生 TLS（`DataKind.Tls`）、符号可见性与 `-fPIC` 共享库**：支持 Mach-O TLV、ELF Local-Exec/Initial-Exec、PE `.tls`，`Local`/`Hidden`/`Weak` 链接属性、`.init_array`/`__mod_init_func` 构造器段与 `.so`/`.dylib`/`.dll` 直接构建。
  7. **Ring-2 生产化闭环**：落地多方言零外链验证汇编器 `mod_asm`（GAS / Intel / NASM / Plan 9 → ELF64 / Mach-O / PE-COFF）；`--gc-stackmap` 一键嵌入目标文件段（无栈协程状态机归属前端 / `taut-kit/coro_kit`）。
- **第二梯队（接口预留与按需扩展）**：
  8. **完整调试变量位置与零开销栈展开表**：DWARF `DW_TAG_variable`、Mach-O Compact Unwind、Windows `.pdata`/`.xdata` SEH。
  9. **结构化内联汇编（`OP_INLINE_ASM`）与额外目标**：ARM32 / Thumb-2（Cortex-M）、Windows ARM64、Wasm64 及可选 IR 级 Instrumented PGO / Sanitizer 插桩钩子。

### 4.2 明确拒绝的 LLVM 历史包袱（Non-Goals）
- ❌ 多套并行指令选择管线（SelectionDAG + FastISel + GlobalISel）。
- ❌ 核心 IR 支持任意位宽整数（`i17`/`i129` 等非 2 的幂次类型留在前端/Legalizer）。
- ❌ 将 C++ 异常人格/RTTI 揉入核心控制流 IR（`invoke`/`landingpad`）；展开信息严格作为只读侧表元数据。
- ❌ 上万个硬编码架构 intrinsic 名称污染核心 IR 规范。

---

## 五、分阶段实施路线图（Phase 0 → Phase E，✅ 已于 `v1.2.0–v1.3.4` 全部落地）

> **实现状态**：以下 Phase 0–E 主线能力均已在 `v1.3.4` 中全部交付并通过全平台 CI、Lean 4（1,744/1,744）及 QEMU/硬件测试；完整里程碑与版本历史见 [roadmap.md](roadmap.md)。

### Phase 0：架构地基升级（前置重构，0 回归）
1. **RA 升级（Fixed-Reg 干扰区间 + RegClass + 变宽 Spill）**（`backend/codegen/regalloc.taut`, `post_ra_verify.taut`, `backend/mir/mir.taut`）：
   - 引入 `M_ARG_IN` / `M_CALL` / `M_RET` 的 Fixed-Reg 干扰区间，释放 `arg_regs` / `fp_arg_regs` 供非冲突区间分配（x86_64 安全 GPR 池 5 → 13）；
   - 修复 `scratch_for` 对 `REG_CLASS_VEC` 错拿 GPR scratch 的隐患；
   - 区分 `fp_callee_saved_regs` 与 `vec_callee_saved_regs`（Win64 `xmm6..15` vs AAPCS64/SysV）；
   - 升级为按字节偏移与对齐（8B/16B/32B）的变宽 Spill 槽分配，并预留 `PRED` 寄存器班位（`>= 128`）。
2. **128 位 `feat_lo` / `feat_hi` 与能力位去重**（`target/pack.taut`, `target/overlay.taut`, 5 架构 `target/*`）：
   - 合并冗余 `has_mul..has_barrier` 字段，升级为 128 位 `feat_lo` + `feat_hi`；
   - 为 `TargetOverlay` 增加 `extra_reserved_regs`。
3. **升级 `KTPK v4` 与双家族 `InstEncodingDesc`**（`target/pack.taut`, `backend/mir/encode_table.taut`）：
   - 保持 `MirOp <= 128`，新增 `M_INTRIN` / `M_EXT_OP` 统一查表分派；
   - 支持 RISC 4-reg/vec/`feat_req` 与 x86 紧凑 CISC 描述子。
4. **元数据与 ABI 地基扩充**（`ir/types.taut`, `ir/module.taut`, `target/pack.taut`）：
   - 新增 `sym_flags`（正交 `PreserveMode` 2 bit、linkage/visibility/inline/ctor）、`param_attrs` / `ret_attrs`（承载 `ctx(0..3)`）、`fixed_param_count`（`varargs`）、`KirModule.pinned_reg_count`、`DataBlob.relocs`、`DataKind.Tls`、`FLAG_FAST_FP` / `FLAG_CONTRACT`；
   - `AbiSpec` 新增 `ctx_regs`、`pinned_regs`、`vec_callee_saved_regs`、`preserve_most_saved_regs` 及全套 `verify_target_pack` 形式化不相交断言。
5. **16B `InstData` 锁定、共享辅助层与测试拆包**（`ir/module.taut`, `backend/codegen/post_ra_opt.taut`, `main_test.taut`）：
   - 锁定 `OP_INTRIN` / `OP_TARGET_OP` / `OP_ASSUME` / `OP_ASSERT`（含 `FLAG_PRECOND` 契约标记）编码，统一 `ir.copy_block_params_from`；
   - 抽离 `backend/codegen/post_ra_opt.taut` 瘦身 `emit_a64.taut` / `emit_x64.taut`；
   - 拆分 3,652 行 `main_test.taut` 为领域化多文件测试套，提速增量编译/校验迭代；
   - 在 x64/AArch64 Windows prologue 加入 `>= 4KB` 内联栈探测循环（零 CRT `__chkstk` 依赖）。

### Phase A：便携原语、正交 ABI、上下文/预留寄存器与完整 C ABI
- 落地 Tier 1 ~25 项 `OP_INTRIN` + Core Legalizer 便携回退 + `OP_ASSUME` / `OP_ASSERT`（`--emit-assert-traps`）；
- 贯通 `cc(...) preserve(most/all)`、`ctx(0..3)`、`pinned_regs N`、`--reserve-reg` 全管线（KIR 解析/打印、Verifier、ISel、RA、`post_ra_verify`、全 4 发射器）；
- 落地 C 可变参数调用（macOS ARM64 栈传 / SysV `al=#xmm`）与 AArch64 HFA / SysV 8-byte 聚合体分类；
- 实测验证：热循环调用 `cc(c) preserve(most)` 零 caller-spill、跨真实 C 回调 `pinned(0)` 保持不变、`ctx(0)` 零 `mov`。

### Phase B：AArch64 & x86_64 完整 SIMD / 密码学 / 位操作扩展 + Lean 4 证明
- **AArch64**：完整 NEON 128-bit ALU/Shuffle/FMA、Crypto（AES/PMULL/SHA256/CRC32）、DotProd/BF16、LSE、`LDP`/`STP` 配对；
- **x86_64**：SSE4.2 + AVX2 + FMA3 + BMI1/BMI2 + POPCNT/LZCNT/TZCNT + AES-NI + PCLMULQDQ + SHA + CRC32；
- 全部新增位域编码纳入 `kova_scripts verify-lean4`（`tools/kova_scripts/verify_lean4.taut`）独立机检，并在 Apple Silicon 与 Linux x86_64 CI 真机实测。

### Phase C：中端性能优化跃升、跨语言三档形式化验证（`kova check`）与 `.kbc` LTO
- **统一抽象域引擎**（区间 + Known-Bits + 差分约束 + 分支窄化）：同时驱动 **CVP/VRP 优化** 与 **`kova check --mode=off|bugfind|strict`（L0-Fast + `--smt` 反例 + `kova verify-equiv` 等价性验证）**，并用 `examples/tiny_c_frontend/` 做非 Taut 前端实测；
- 支配树跨块 `mem_opt`（复用 `ir/dom.taut`）；
- 自底向上 `InferAttrs`（自动推导内部函数 `readonly`/`noalias`/`no_trap`）；
- 计数循环自动向量化（`i32`/`i64`/`f32`/`f64` 标量循环 → `v128` 主循环 + 标量尾）；
- 尾递归转循环（TRE）与跨 `.kbc` 内存 LTO 链接入口（`kova exe --lto` / `kova link --lto`）。

### Phase D：RISC-V & Xtensa 完整扩展 + Tier 4 逃生舱与运行时分派
- **RISC-V 64/32**：`+zba` / `+zbb` / `+zbc` / `+zbs`、`+zkn`/`+zbkc` 密码学、RVV 1.0 基础向量编码，QEMU 实跑验证；
- **Xtensa（ESP32-S3）**：MAC16 / 浮点 / Density / 硬件循环与 `+esp-pie` 128-bit AI SIMD 数据表化，QEMU 实跑验证；
- `OP_TARGET_OP` 透传逃生舱与 `@target_dispatch`（CPUID / `AT_HWCAP` / `sysctl` 运行时特征探测与分派）。

### Phase E：生产级对象/链接、展开/调试与 Ring-2 闭环
- 贯通 Mach-O / ELF / PE-COFF 与内置链接器的 `DataBlob.relocs`、`DataKind.Tls`、`Local`/`Hidden`/`Weak` 可见性、`.init_array`/`__mod_init_func`、`-fPIC` 与 `.so`/`.dylib`/`.dll` 共享库直出；
- 补齐 DWARF 局部变量位置（`DW_TAG_variable`）、Mach-O Compact Unwind 与 Windows `.pdata`/`.xdata` SEH；
- 落地多方言验证汇编器 `mod_asm`（GAS / Intel / NASM / Plan 9），并打通 `--gc-stackmap` 一键嵌段；
- 预留/补齐结构化 `OP_INLINE_ASM`、ARM32 Thumb-2 / Windows ARM64 扩展与全量 10 道门禁终审。
