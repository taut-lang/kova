# 00. 愿景与根因诊断：为什么必须重写，而非修补 LLVM？

在动手设计下一代编译器基础设施之前，必须先诚实且精准地回答一个问题：**LLVM 今天的痛点，是实现细节的债务，还是架构层面的结构性死锁？**

如果只是实现债务，应当去给 LLVM 提 PR；但深入剖析后可以发现，LLVM 的四大核心问题高度耦合，根植于其二十多年前定型的底层抽象与协作模型中。

---

## 一、LLVM 四大病灶的深度根因剖析

### 1. 臃肿（Bloat）：地质层堆积与抽象泄漏

LLVM 的代码库已膨胀至数千万行，单个完整后端往往需要 3 万~10 万行以上 C++ 与 TableGen。根因有三：

- **指针追踪式 OOP 数据结构**：
  `llvm::Value`、`User`、`Use`、`Instruction`、`BasicBlock` 都是堆上独立分配的 C++ 对象，通过侵入式双向链表与指针互联。每条指令不仅消耗 120~200+ 字节内存，还需要维护复杂的 `Use-Def` 双向链表与 RTTI（`isa<>` / `dyn_cast<>`）。数据结构本身的重量直接传导到整个生态。
- **三套指令选择框架长期共存（“地质层效应”）**：
  LLVM 后端历史上先后演化出 **SelectionDAG**（基本块局部 DAG，功能最全但极其复杂且慢）、**FastISel**（为 `-O0` 打的补丁，仅覆盖部分架构与指令子集）、**GlobalISel**（意图取代 SelectionDAG，但推进近十年仍未彻底统一所有目标）。每套框架都在不断累积代码与特例。
- **TableGen 的“伪声明式”陷阱**：
  TableGen 本质上是一个缺乏现代类型系统与语义检查的记录展开宏语言，它在 `.td` 文件里大量嵌入原始 C++ 字符串片段。结果是：简单模式用 `.td` 写，稍复杂的合法化、寻址模式、ABI、调用栈帧全都溢出到庞大的 `*ISelLowering.cpp`、`*ISelDAGToDAG.cpp`、`*FrameLowering.cpp` 中，既丧失了声明式的可分析性，又保留了极高的学习与调试门槛。

### 2. 缓慢（Slow Compilation）：内存局部性崩塌与重复计算

即使开启 `-O0`，LLVM 的编译速度也远逊于 QBE、Cranelift、TPDE 或 Go 编译器；而在 `-O2` 下更是大型工程构建耗时的头号元凶：

- **Cache Miss 主导运行时**：指针跳转遍历基本块、指令、Use 链导致 CPU 大量时间停顿在 L2/L3 甚至主存等待上。
- **Pass 管线反复扫描与分析失效**：
  经典优化管线由上百个独立 Pass 串联。例如 `InstCombine`（贪心迭代不动点窥孔优化）在一个 `-O2` 流程里要反复执行 5~8 遍；每一次 IR 变动又会导致 `DominatorTree`、`LoopInfo`、`ScalarEvolution`、`MemorySSA` 反复失效与重建。
- **SelectionDAG 的“建图-拆图”重税**：
  每个函数进入后端时，每个基本块都要从 SSA IR 重建一套全新的 `SelectionDAG` 节点图，做多轮 Type Legalize -> DAGCombine -> Op Legalize -> DAGCombine -> ISel -> Schedule，再整个销毁并转成 `MachineInstr`。
- **单线程中心化上下文**：
  `LLVMContext` 非线程安全，模块级优化天然串行；ThinLTO 虽缓解了链接期并行度，但核心数据结构仍未按“天然无锁函数级并行”设计。

### 3. 跨架构不一致（Cross-Arch Divergence）：职责错位与验证缺失

用同一个语言编译到 `x86_64`、`aarch64`、`riscv64`、`arm`、`wasm`、`xtensa`，经常会遇到性能悬殊、ABI 微妙不兼容、甚至 Cold-Arch 专属 Miscompile：

- **最著名的架构错位——ABI Lowering 放在了前端**：
  LLVM IR 本身缺乏表达 C ABI 聚合传递规则的一等抽象。因此 **Clang 自己实现了极其庞大的 `TargetInfo` ABI 降级逻辑**（结构体拆成两个 `i64`、何时用 `byval`/`sret`、何时塞进浮点寄存器 vs 通用寄存器、符号扩展标记等）。
  后果是灾难性的：**每一个非 Clang 前端（rustc、Zig、Swift、Julia、以及任何新语言）都必须为每一个目标架构重新逆向并手写一遍 C ABI 降级规则！** 不仅导致跨语言/跨架构 FFI 经常出 Bug，也让支持一个新架构的成本乘以“前端数量”。
- **各架构后端走不同流水线**：
  AArch64 在 `-O0` 用 GlobalISel，x86 用 FastISel + SelectionDAG，RISC-V 用 SelectionDAG，部分冷门架构只支持 SelectionDAG。合法化行为、溢出策略、内联汇编语义在各架构间难以保持一致。
- **缺乏基于形式化语义的跨架构验证**：
  指令编码、指令选择规则与 IR 语义之间没有机器可验证的单一事实源（Single Source of Truth）。Tier-1 架构靠海量用户踩坑保底，Tier-2/Tier-3 架构长期处于“能跑就行”的脆弱状态。

### 4. 硬件支持困难（Hardware Bring-Up Barrier）：以 ESP / Xtensa 为解剖样本

Espressif 的 **Xtensa 架构（ESP8266 / ESP32 / ESP32-S2 / ESP32-S3）** 在长达 7+ 年里难以完整进入 LLVM 上游，不是 Espressif 工程能力不行，而是 LLVM 架构的**系统性排异反应**的完美缩影：

1. **治理与接口死锁（“进上游难如登天，在树外每周爆炸”）**：
   - LLVM 没有稳定的 Target Plugin ABI。所有后端静态编入单体仓库，直接依赖几十个高频变动的内部 C++ 头文件。
   - **树外维护（Out-of-Tree）**：厂商必须 fork 整个千万行仓库，每隔几天/几周就被上游重构震碎，长期背负沉重的 rebase 债务；开发者必须安装“特供版 LLVM/Clang/Rustc”，生态彻底割裂。
   - **进入上游（Upstreaming）**：因为上游每次重构内部 API 都要同步修改树内全部 20+ 个后端，核心维护者不得不设置极高门槛（长期维护承诺、专属 Buildbot、苛刻的增量 patch 拆分评审）。厂商芯片生命周期是 1~3 年，上游合入周期是 3~7 年——**时间尺度完全错配**。
2. **一处新增，八处爆破**：
   在 LLVM 生态增加一个硬件目标，改动散落在：
   `Triple` → `BinaryFormat/ELF` → `Object` → `MC` → `Target/<Arch>` → `Clang/Basic/Targets` → `Clang/CodeGen/TargetInfo` → `lld/ELF/Arch` → `compiler-rt`。没有内聚的“目标包”边界。
3. **隐式硬件假设固化（冯·诺依曼平坦寄存器机偏见）**：
   LLVM 骨子里假设目标是一台平坦地址空间、正交 32/64 位通用寄存器、统一 PC-relative 或大立即数寻址的 RISC/CISC 处理器。而 Xtensa（以及大量 MCU、DSP、AI 加速器）恰好踩中了所有反例：
   - **滑动窗口寄存器文件（Windowed Registers）**：`CALL4`/`CALL8`/`CALL12` + `ENTRY`/`RETW` 会旋转物理寄存器窗口，与传统 caller/callee-saved 平面模型格格不入。
   - **负偏移短距字面量池（`L32R`）**：加载 32 位常量必须依赖放在指令**之前**一定字节范围内的 Literal Pool，要求后端具备精确的指令字节估算与常量岛（Constant Island）穿插能力。
   - **Harvard / 分离地址空间与访问宽度约束**：IRAM、DRAM、Flash 分属不同总线特性（例如 ESP32 IRAM 只允许 32 位对齐读写，读 1 字节必须拆成 32 位读+移位掩码）。
   - **零开销硬件循环（`LOOP`/`LOOPNEZ`）与 16/24 位混合密度指令（Density Option）**。
   - **高度可配置芯片家族**：ESP8266、ESP32、ESP32-S2、ESP32-S3 同属 Xtensa，却在窗口模式、FPU、PIE 向量扩展、MAC16、硬件缺陷（Silicon Errata）上各不相同——如今大量 RISC-V 定制芯片（ESP32-C3/C6/P4、平头哥、各家 NPU/DSP）也面临完全一样的“基础 ISA + 厂商私有扩展”问题。

---

## 二、Kova 的六条核心设计铁律（Non-Negotiable Tenets）

针对上述四大根因，Kova 从第一天确立以下六条不可妥协的架构铁律：

### 铁律 1：Out-of-Tree First（树外一等公民）
> **任何硬件厂商或研究者，都不应该为了支持一块新芯片而去 fork 编译器，更不需要等待上游审批。**

目标架构被打包为版本化、自包含、可动态加载的 **Target Pack（`.ktpk`）**，通过严格语义版本化的 **Target Contract** 与核心编译器交互。支持“基础架构 + 扩展叠加（Extension Overlay）”，厂商添加自定义指令只需发布几百行声明式 Overlay 包。

### 铁律 2：Single Pipeline, Tiered Effort（单一管线，分级发力）
> **绝不出现第二套指令选择或合法化框架。**

从 `x86_64` 到 `ESP32`，从 `-O0` 到 `-O3`，全部运行在同一套 `Kova-ABI -> KIR -> LIR -> MIR -> Emit` 流水线上。速度与质量的权衡完全通过“跳过的优化级别与算法复杂度档位”控制，彻底消灭架构分叉。

### 铁律 3：Data-Oriented & Parallel-by-Default（数据导向，默认并行）
> **编译速度不是后期优化出来的，而是由内存布局与并发边界在一开始决定的。**

全链路采用平坦 Arena + Structure-of-Arrays（SoA）+ 紧凑 `u32` 句柄。函数之间完全隔离、天然无锁并行；每个函数编译完即整体重置 Arena，杜绝细粒度堆分配。

### 铁律 4：ABI Belongs in the Backend（ABI 归后端，前端只谈语义）
> **前端只需表达类型与调用约定名，永远不再手写架构相关的结构体拆分与寄存器分配规则。**

`Kova-ABI` 作为后端入口的第 0 层，依据 Target Pack 中的声明式 ABI 规则统一降级。任何前端接入 Kova，即刻自动获得所有目标架构的准确 C FFI 兼容性。

### 铁律 5：Declarative Core + Minimal Cross-Platform Escape Hatch（声明式为主，跨平台沙箱兜底）
> **90%+ 的架构差异用强类型声明式 DSL（`.kisa` / `.kabi` / `.kisle`）描述；余下 10% 奇异硬件特性通过稳定、跨平台的沙箱 Hook（Wasm Component / 稳定 ABI）扩展。**

这意味着 Espressif 只需构建并发布**一份** `xtensa-esp32s3.ktpk`，即可不经重新编译直接运行在 Linux、macOS、Windows 宿主机上的任意 Kova 工具链中。

### 铁律 6：Executable Semantics & Built-in Verification（语义可执行，正确性内建）
> **冷门架构与热门架构享有同等的正确性保障。**

ISA 规范内建可选的操作语义（借鉴 Sail / Alive2 思路），同一份规范同时生成编码器、反汇编器、SMT 规则等价性检查器以及**零依赖功能仿真器**。哪怕 CI 服务器上没有一块物理 ESP32，也能全自动跑完差分正确性验证（`kova-tck`）。
