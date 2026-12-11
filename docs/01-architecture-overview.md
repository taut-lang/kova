# 01. Kova 整体分层架构

本文定义 Kova 的全局管线拓扑、分层边界、并发与增量缓存模型，并与现有主流编译器后端架构进行清晰定位对比。

---

## 一、单一分层管线全景（Single Stratified Pipeline）

Kova 彻底放弃 LLVM 中“前端做 ABI + SelectionDAG/FastISel/GlobalISel 三轨并行 + MC 独立体系”的复杂拓扑，收敛为**五层职责极度清晰的单向降级管线**：

```mermaid
flowchart TD
    FE["Frontend (C / Rust / Zig / Custom Lang)<br/>Semantic Types + Signatures + High-Level SSA"]
    L0["Layer 0: Kova-ABI<br/>Target-Driven Calling Convention Lowering"]
    L1["Layer 1: KIR (Kova Mid-Level SSA IR)<br/>Block-Args SSA · Explicit AddrSpace · Tier 0~3 Opt / aegraph"]
    L2["Layer 2: LIR (Legalized SSA IR)<br/>Same Flat Arena · Capability-Driven Generic Legalizer"]
    L3["Layer 3: MIR (Machine SSA -> Post-RA MIR)<br/>KISLE Declarative ISel · Unified RA · Shared MCU/DSP Passes"]
    L4["Layer 4: Direct Binary Emitter & kova-link<br/>Auto-Generated Encoder · 内存直通增量链接 · GC-Sections/ICF · ELF/Mach-O/PE-COFF/Wasm/RawBin"]

    TP["Loadable Target Pack (.ktpk)<br/>isa.kisa + abi.kabi + isel.kisle + optional hooks.wasm"]
    OV["Extension Overlays<br/>e.g. +rv32c, +esp-pie, +esp32-errata"]

    FE --> L0 --> L1 --> L2 --> L3 --> L4
    OV --> TP
    TP -. "ABI Rules" .-> L0
    TP -. "DataLayout & AddrSpace" .-> L1
    TP -. "Capabilities" .-> L2
    TP -. "ISel DFA & RegModel & Passes" .-> L3
    TP -. "Bit Encodings & Relocs" .-> L4
```

### 各层契约与不变量（Layer Contracts）

| 层级 | 输入 | 输出 | 核心不变量（Invariants） |
| :--- | :--- | :--- | :--- |
| **Layer 0: Kova-ABI** | 带语义聚合类型与 CallingConv 标签的函数签名与调用点 | 显式寄存器/栈槽传递、sret/byval 明确化的 KIR 签名 | 前端零目标硬编码；所有前端对同一 Target 产出完全一致的 ABI |
| **Layer 1: KIR** | 规范化高/中层 SSA 函数 | 优化后的 KIR 函数 | 严格 Block-Parameter SSA；无隐式目标寄存器；仅含显式 `poison/freeze`；显式地址空间 |
| **Layer 2: LIR** | KIR + Target 能力声明 | 所有值类型与操作均为目标**合法（Legal）**的 SSA | **与 KIR 共用同一平坦 Arena 数据结构**（只是合法子集标记），零建图/拆图税 |
| **Layer 3: MIR** | 合法 LIR | 物理寄存器已分配、指令尺寸与偏移已确定的机器指令序列 | RA 前保持虚拟寄存器 SSA（支持高效 coalescing 与 remat）；RA 后显式帧布局、常量池与分支松弛完成 |
| **Layer 4: Emit & Link** | Post-RA MIR | 目标文件、裸机镜像、JIT 内存页，或经内置 **`kova-link`** 内存直通增量链接生成的最终可执行文件/库（ELF / Mach-O / PE-COFF / Wasm） | 编码位图直接源自 `.kisa` 单一事实源；免 `.o` 磁盘往返，默认函数级 GC-Sections 与 ICF，保障极速链接与极小体积 |

---

## 二、为什么 LIR 与 KIR 共用同一数据结构？（消灭 SelectionDAG 税）

LLVM 后端最昂贵的环节之一，是把 `LLVM IR` 翻译进完全不同的 `SelectionDAG` 数据结构，合法化后再翻译成 `MachineInstr`。

Kova 吸收了 **GlobalISel + Turboshaft + Cranelift** 的核心教训：
- **LIR 不是一种新 IR，而是 KIR 加上「合法性约束（Target Legality Predicate）」的同一内存表示。**
- 合法化（Legalization）直接在平坦的 KIR Arena 中做就地（或单次拷贝流式）SSA 改写：
  - 目标不支持 `i64`？Core Legalizer 自动将 `add.i64` 改写为 `add_carry.i32` 对；
  - 目标无硬件浮点？自动改写为对应 ABI 软浮点 libcall；
  - 目标 IRAM 仅支持 32 位对齐访问？自动将 `load.i8 ptr<iram>` 改写为 32 位对齐加载 + 移位掩码。
- 完成后，**单遍扫描 LIR -> KISLE 声明式规则树 -> 直接产出 MIR**。没有 DAG 重建、没有块局部割裂（跨基本块信息得以保留）、没有三套 ISel 维护负担。

---

## 三、在现代编译器版图中的精确定位

Kova 并非盲目造轮子，而是站在前人肩膀上瞄准一个**当前完全空缺的象限**：

| 维度 | LLVM | Cranelift | QBE | TPDE | **Kova (目标定位)** |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **主要目标** | 极致峰值性能全能霸主 | Wasm/JIT 安全快速后端 | 极简 C 教学/轻量后端 | LLVM IR 极速 `-O0` 后端 | **高速 + 跨架构一致 + 硬件可插拔的通用/嵌入式基础设施** |
| **IR 内存模型** | 堆指针链表 OOP（重） | 平坦 Arena + Block-Args（轻） | 紧凑静态池（极轻） | 极薄直通层 | **平坦 SoA Arena + Block-Args + 显式 AddrSpace** |
| **ISel 架构** | 3 套混战 + TableGen + C++ | ISLE 声明式（很优秀） | 硬编码 C（仅 3 架构） | 硬编码模板（仅 2 架构） | **单一 KISLE 声明式 + 自动生成 DFA** |
| **编译速度** | 慢（1x 基线） | 快（5~15x） | 极快（10~20x） | 极快（15~30x） | **分级：Tier 0 15~25x，Tier 2 5~8x** |
| **峰值代码质量** | 100%（黄金标准） | ~80~88% | ~70~75% | ~LLVM `-O0` | **Tier 2/3 实测达到 LLVM 22 `-O2` 的 `1.021×` geomean（接近打平，且 `-Oz` 与产物体积 `-55%`）** |
| **C ABI 归属** | 散落在各前端 | 部分手写/靠调用方 | 仅内置简单 SysV | 依赖 LLVM IR 已降级 | **后端一等公民（`Kova-ABI` 声明式统一降级）** |
| **MCU / 奇异硬件** | 极痛（ESP 7 年难进上游） | 不关注（聚焦 64 位现代 CPU） | 不支持 | 不支持 | **一等设计目标（窗口寄存器 / 字面量池 / Harvard / 硬件循环）** |
| **树外插件扩展** | 无（必须 fork 编译） | 静态 Rust crate | 无 | 无 | **版本化 `.ktpk` + Overlay + 跨平台 Wasm Hook** |

**一句话总结定位**：
> 把 **Cranelift 的现代平坦数据导向 + ISLE + aegraph 架构**、**TPDE 的极速 Tier-0 直通理念**、**Sail 的可执行 ISA 形式化思想**，与 **面向全谱系硬件（桌面 + MCU + 异构定制芯片）的 Out-of-Tree Target Pack 生态** 融合成一套干净的现代编译器基座。

---

## 四、并发架构与内建增量缓存

### 1. 内存与并发边界（Zero-Contention Architecture）

```
┌──────────────────────────────────────────────────────────┐
│  GlobalContext (Immutable after load / Append-only Intern)│
│  - Interned Types, String/Symbol Table                   │
│  - Loaded TargetPack (Compiled DFA Tables, RegTables)    │
│  - Module Function Summaries (for Thin-Parallel LTO)     │
└──────────────┬─────────────────────────┬─────────────────┘
               │ (Read-Only Shared)      │ (Read-Only Shared)
     ┌─────────▼──────────┐    ┌─────────▼──────────┐
     │  Worker Thread #1  │    │  Worker Thread #N  │
     │  ThreadLocal Arena │    │  ThreadLocal Arena │
     │  Compile Fn A      │    │  Compile Fn Z      │
     │  (Bulk Reset!)     │    │  (Bulk Reset!)     │
     └─────────┬──────────┘    └─────────┬──────────┘
               └────────────┬────────────┘
                            ▼
             Deterministic Object / Code Stitcher
```

- **零锁编译**：函数编译阶段严格只读访问 `GlobalContext`，一切中间状态（KIR/LIR/MIR/DominatorTree/LiveIntervals/aegraph）均分配在工作线程私有的 `BumpArena` 上。
- **零析构税**：一个函数生成机器码字节流后，直接 `arena.reset()`（指针归零），不触发成千上万次 `free`/`drop`。
- **确定性输出（Reproducible Builds）**：无论并行调度顺序如何，最终符号表、段顺序、重定位顺序按规范索引确定性拼接，保证比特级可复现构建。

### 2. 内容寻址函数级增量缓存（Built-In Compilation Cache）

传统构建系统（Make/CMake/Ninja）只能按 `.c`/`.rs` 文件粒度缓存，改一个头文件重编半个工程。
Kova 由于函数 IR 具备紧凑规范二进制表示（`.kbc`）且无隐藏全局副作用，天然支持**函数级内容寻址缓存**：

```
CacheKey = SHA256(
    CanonicalKIR(fn),
    ResolvedCalleeSummaries(fn),
    TargetPackHash(target + overlays + cpu_features),
    OptTier + CodegenFlags
)
  └──> Cached CompiledArtifact { machine_code, relocs, stack_map, debug_info }
```

在开发迭代（`-O0`/`-O1`）甚至 CI 增量构建中，未受实质语义影响的函数直接以微秒级命中缓存，绕过全部优化、选指与寄存器分配。同时，对于 Rust / Zig / Mojo 等重度泛型单态化语言产生的大量同构函数（如不同指针类型的容器实例化），规范化后的 `CanonicalKIR` 哈希天然重合，直接实现**编译期跨函数去重（ICF）**，大幅缓解单态化编译爆炸。

---

## 五、三圈层模块化边界（防止未来演化为第二个单体巨兽）

为了在支持现代多元编程语言（系统语言、AI 算子/异构计算、托管 GC、代数效应/协程、Wasm 沙箱）的同时彻底杜绝内核膨胀，Kova 在横向管线之外施加严格的**三圈层组件隔离**：

- **Ring 1（Universal Core）**：上述 `Layer 0 ~ Layer 4` 极简通用内核，永远保持小而稳（~60 核心 Op + 保证尾调用 + 多值返回 + 多地址空间 + 干净别名/效应标注 + `f16/bf16` 与作用域屏障）。
- **Ring 2（Opt-In Composable Modules）**：按需加载、不使用即零开销的正交能力模块——`kova-mod-gc`（Safepoint/StackMap）、`kova-mod-coro`（协程状态机与栈切换）、`kova-mod-simt`（SIMT 收敛分析与异构内存降级）、`kova-mod-wasm`（WasmGC/FX 与结构化控制流；其核心 **CFG Structurizer** 与 `kova-mod-simt` 的 SPIR-V/WGSL/Metal 发射共享复用）、`kova-mod-comptime`（可嵌入 KIR 解释器与 Tier-0 JIT）。
- **Ring 3（Strictly Outside Kova）**：前端类型/借用系统、AI Prompt/Agent 编排（BAML/DSPy 类）、高层张量切块与自动微分/自动调度（Triton/Helion/Exo 类）、以及具体 GC/协程运行时策略。**Kova 明确不做无限自定义方言的第二个 MLIR**。

> 详细语言全景调研与准入门槛见 [06-language-landscape-and-boundaries.md](06-language-landscape-and-boundaries.md)。
