# 10. Kova 逐层形式化验证蓝图（Per-Layer Formal Verification）

> **核心问题**：能不能让 Kova 的**每一层**（从 `Kova-ABI` 到 `KIR`、`LIR`、`KISLE`、寄存器分配、布局、编码乃至 `kova-link`）都具备形式化验证能力，同时又**绝不陷入 CompCert 式的慢编译、难扩展陷阱**？
>
> **答案：完全可能，而且正是 Kova + Taut 结合的终极杀手锏！**

---

## 一、核心方法论：三轨分层验证（不拖慢日常编译的黄金公式）

传统全证明编译器（如 CompCert）把所有优化与启发式算法都塞进 Coq 证明，代价是优化弱、演进慢、接新硬件极难。
现代形式化编译工程（Alive2、VeriISLE、regalloc2 checker、CakeML、Taut 4-Pillar Meta-Verification）已经指明了**工业级高速可验证编译器**的三轨公式：

1. **轨道 A — 编译器源码静态不变量（Taut 宿主 L0~L3，0 运行期开销）**：
   直接在 Kova 源码里用 Taut 的 `FarkasUnsat`、`BvBoundsUnsat`、`linear record`、`decreases`、`@verify.model_check` 静态证明内存安全、无位域截断、管线阶段门禁与不动点终止性。
2. **轨道 B — 规则级离线 AOT 证明（构建/打包期只证一次，用户编译 0 开销）**：
   `aegraph` 代数重写规则、Core Legalizer 模板、`.kisle` 选指规则、`.kisa` 压缩与编码/解码往返，都在**编译器构建期或 Target Pack 打包期**用 `QF_BV` SMT + 零求解器 Alethe/Proof-Kernel 证书一次性穷举证明。
3. **轨道 C — 极小可信后置校验器（Post-Pass Validator，放飞复杂算法，极小 TCB）**：
   对于寄存器分配、指令调度、链接重定位等高度启发式算法，**不去死磕证明复杂算法本身**，而是由一个极小（几百行）、经 Taut 自身形式化验证的线性时间后置校验器验证输出结果（如 RA 后符号值流等价校验、链接后重定位边界校验、可选整函数 `--validate` Translation Validation）。

---

## 二、Kova 全 6 层形式化验证矩阵

| 层级 | 核心职责 | 形式化验证手段 | 验证时机 | 速度影响 |
| :--- | :--- | :--- | :--- | :--- |
| **Layer 0: `Kova-ABI` & `kova-abi-bridge`** | `@repr(C)` 布局、调用约定降级（`fast`/`c`/`stdcall`/`win64`/`sysv`/`tailcc`/`xtensa-windowed`）、C-ABI Thunk 合成 | 1. Taut L0 证明结构体字段对齐、无重叠、总大小单调性；<br>2. `QF_BV` 证明 `caller_pack` 与 `callee_unpack` 往返恒等；<br>3. `kova-tck` 与目标平台真机 `clang`/MSVC ABI 黄金矩阵差分 | 构建期 + CI 打包期 | 用户编译 **0 开销** |
| **Layer 1: `KIR` & `aegraph` 优化** | 16B 平坦 Arena、支配树 Verifier、Tier 1~2 `aegraph` 代数重写 + GVN + LICM | 1. Taut L0 消除 Arena 越界检查 + `linear record` 块封口门禁；<br>2. **Alive2 风格规则级精化证明**：每条 `aegraph` 重写规则经 `QF_BV` 证明 `rhs ⊑ lhs`（精确建模 `poison`/`nsw`/`nuw`/`ovf`）；<br>3. 可选 `--validate-opt` 整函数 Translation Validation | 规则离线证明 + 按需 `--validate` | 日常 **0 开销** |
| **Layer 2: `LIR` Core Legalizer** | `i64 -> 2×i32`、宽窄整数、缺失指令展开、`ptr<iram>` 32-bit RMW 合法化 | **100% 有限位向量等价证明**：Legalizer 降级模板全部为无循环有界位向量恒等式，构建期经 `QF_BV` 100% 穷举验证，零死角 | 编译器构建期 | 用户编译 **0 开销** |
| **Layer 3A: `KISLE` 声明式选指** | `.kisle` 模式匹配规则 → 确定性 DFA（`LIR -> MIR`） | **VeriISLE 风格打包期全自动证明（`kova pack verify`）**：结合 `.kisa` 的指令操作语义 `sem = { ... }`，对每条 `.kisle` 规则自动证明 `sem(LIR) ⊑ sem(MIR)` 并导出零依赖 Alethe / 6-Theory Kernel 证书 | Target Pack 打包期 | 用户编译 **0 开销** |
| **Layer 3B: 寄存器分配 & 栈帧布局** | `FastRA` / `SsaRA`、溢出、合并、窗口寄存器轮转 | **Verified Post-RA Symbolic Value-Flow Checker**（借鉴 `regalloc2` checker + CompCert `Allocproof`）：分配器全速演进，极小经 Taut 验证的 $O(N)$ 校验器逐指令核验物理寄存器/栈槽中的符号值与 RA 前 SSA 定义逐一等价 | Debug/CI 默认开启，Release 可选 `--verify-ra` | 极低（$O(N)$ 毫秒级） |
| **Layer 3C: 后端布局（Island / 压缩 / 松弛）** | `L32R` 字面量池、16-bit Density 压缩、分支松弛 | 1. Taut `decreases` + `@verify.model_check` 证明迭代收敛必终止（无震荡死循环）；<br>2. `.kisa` `compresses` 规则打包期 SMT 等价验证；<br>3. 发射前硬断言每条偏移精确落入指令位域 | 构建期 + 打包期 + 发射前 $O(N)$ | 几乎为 **0** |
| **Layer 4 & 4.5: 二进制编码 & `kova-link`** | `.kisa` 位图打包、重定位修补、ELF/Mach-O/PE-COFF/Wasm 输出 | 1. **Taut `BvBoundsUnsat` 已知位域证明**（已在 Spike 4 实现 100% L0Fast 证明 `(hi & lo) == 0` 与零截断 `as UInt32`）；<br>2. 打包期证明 `decode(encode(inst)) == inst` 往返恒等；<br>3. **Post-Link Relocation Verifier**：独立极小线性校验器核查最终所有段不重叠、重定位不溢出、符号绑定闭合 | 编译器/Pack 构建期 + 链接后可选核查 | 日常 **0 开销** |

---

## 三、透明披露：端到端最小可信计算基（Minimal TCB）

按照上述逐层验证体系落地后，整个 **Taut + Kova** 生态的最终剩余 TCB 将缩减到史无前例的极小集合：
1. **零依赖 6-Theory Proof Kernel + Alethe 回放核**（不足 2,000 行，已有 Rust / Python / 纯 Taut 三路独立交叉审计）；
2. **`.kisa` 中对物理硬件 ISA 的语义规格转录本身**（由 `kova-tck` 在真机 / QEMU / 官方 ISA 规范测试套上持续差分对齐）；
3. **零行 C 胶水**：底层 OS 内存与参数适配已全部收口为 100% 纯 Taut `@target` PAL（[cli_os.taut](../cli_os.taut)、[backend/pipeline/jit_pal.taut](../backend/pipeline/jit_pal.taut)），其余仅剩 OS 系统调用边界与物理硅片本身。

> **当前最新实测基线**：`21,399` 条 Taut 编译期证明（`taint_reasons == []`）、`2,077 / 2,077` 条独立 **Lean 4** 机检定理（覆盖全部 6 架构编码器含 ARM32 Thumb-2 + 规则证明器 + `ir/abstract_proofs.taut` 抽象域/对齐定理，`0 sorry`、`0` 非健全公理）、`18/18` 条 Z3 `2⁶⁴` 定理（10 组 50+ Track-B 规则 + 3 组负对照 + 5 组多基本块双数组 `QF_ABV` 内存 Alive2 TV）、`89/89` 单元测试，以及 5 套行业级验证（`abi-cafe` 103/103、Csmith/YARPGen 120/120 + 20 Live Z3 TV、Berkeley TestFloat 2,165/2,165 位精确 IEEE-754、Wasmtime 36/36 + Apple `xcrun metal` AIR）。

---

## 四、面向所有上层语言的跨层形式化服务（Verification-as-a-Service：`kova check`）

上述一至三节保证的是 **「Kova 编译器自身不错」**；在此基础上，Kova 进一步把底层普适形式化能力开放为三档可选服务，使**任何基于 Kova 构建的编程语言（C / Rust / Zig / Go / AI DSL / 新语言，而非仅限 Taut）** 均能直接获得缺陷挖掘与健全性验证，且对日常编译 **0 性能惩罚**：

### 4.1 三档验证模式与精确上限

| 档位 | 命令 / 模式 | 精确上限（100% 保障） | 明确边界（不承诺） |
| :--- | :--- | :--- | :--- |
| **档 0：`off`** | 默认 `kova compile` / `exe` | 100% SSA 结构/支配/类型闭合；100% 静态 ABI 契约（`CallConv × PreserveMode × ctx × varargs × pinned_regs`、`@repr(C)` 布局、`.ktpk` 位域无重叠）；`OP_ASSUME` 免费喂给优化器 | 不检查数据依赖型 UB（除零、溢出、动态越界） |
| **档 1：`bugfind`** | `kova check --mode=bugfind`（推荐其他语言 CI 默认） | **零误报确定性缺陷猎手（Refutation Soundness）**：100% 捕获 `poison` 确定外泄、`mmio` 漏 `volatile`、`iram` 宽度违约、非法原子内存序、写只读段、`readonly`/`noescape` 标注自相矛盾与 **Class 6c `load.invariant` 写别名矛盾**；开启 `--smt` 时经 `QF_BV` 有界展开（$k$-BMC）为除零、`INT_MIN/-1`、移位越界、溢出、栈槽/全局越界与 `OP_ASSERT` 违约返回**可复现反例输入**；配合 `kova verify-equiv` 定位前端降级/Pass 语义回归 | 不证明全局“无 bug”；未标注循环不刷误报 |
| **档 2：`strict`** | `kova check --mode=strict`（Fail-Closed 健全性验证） | **全输入域（$2^{64}$）IR 级 Floyd-Hoare 验证 + 端到端编译保真**：100% 证明零算术/移位/溢出/除零/`poison` UB；100% 证明栈槽、静态全局区与带边界 `OP_ASSUME` 切片的内存安全与对齐；支持 `requires`/`ensures`/循环 `invariant`/可选 `decreases` 终止性与 Alethe/SMT 证书导出；结合 `verify-equiv` + Lean 4 编码证明 + `post_ra_verify` + `post_link_verify` 形成端到端近 CompCert 级保真链 | 严格守住 Ring-3 边界：不在 IR 层内建任意堆指针分离逻辑/Rust 借用检查、多线程任意交错死锁证明、无不变量复杂非仿射循环（不可判定）、以及大规模非线性浮点误差界 |

### 4.2 极简零膨胀架构实现
1. **KIR 契约原语（16B `InstData` 零膨胀）**：仅增加 `OP_ASSUME`（前提/精化/入口 `requires`）与 `OP_ASSERT`（证明义务/出口 `ensures`/循环 `invariant`），通过现有 `op_flags` 标记位（`FLAG_PRECOND` / `FLAG_INVARIANT`）区分调用点/循环头角色；内联时被调函数入口 `OP_ASSERT` 自动转为调用点证明义务。
2. **`OP_ASSERT` 运行时语义**：静态证明通过即 0 成本擦除；未证明时，`strict` 模式下编译失败，`bugfind`/`off` 模式默认擦除，显式传入 `--emit-assert-traps` 时降级为运行时 `trap`。
3. **一份抽象域引擎服务双处**：支配树「区间 + Known-Bits + NonNull + 分支窄化」引擎（[ir/abstract.taut](../ir/abstract.taut)）同时驱动 **Phase C 的 CVP/VRP 优化** 与 **`kova check` L0-Fast 验证**（毫秒级消化 70–85% 义务，余量按需交给 [verify/smt_export.taut](../verify/smt_export.taut) Z3 `QF_BV` 求解或给反例）。
