# 06. 近五年新编程语言全景调研与 Kova 分层边界设计（2021–2026）

设计一套面向未来 10~20 年的编译器基础设施，不能只盯着 C/C++/Rust 这些既有生态。2021–2026 年间，编程语言界在 **AI 异构计算、AI-Native / Agent 工具链、新型内存安全模型、代数效应与并发、以及 WebAssembly 沙箱化** 等方向爆发了密集创新。

本文系统调研近 5 年（尤其是近 2 年面向 AI 与异构计算）的代表性新语言，解剖它们在 LLVM / MLIR / Cranelift 上遇到的真实后端痛点，并据此明确 Kova 的 **「三圈层边界与防过度拟合铁律」**——既让各类现代语言获得前所未有的底层支撑，又确保内核永远精简、正交、不向任何单一范式妥协。

---

## 一、2021–2026 新兴编程语言全景与后端痛点矩阵

按语言范式与底层计算特征，近五年新语言可清晰归为 **6 大阵营**：

### 阵营 1：AI 算子 / GPU / NPU / 异构加速语言（2024–2026 最猛浪潮）
- **代表语言**：
  - **Mojo**（Modular，基于 MLIR，Python 语法 + 系统级性能 + 异构 GPU/CPU/TPU 编译）
  - **Triton**（OpenAI，块级 GPU Kernel 语言，PyTorch 2 编译器基座）
  - **TileLang**（DeepSeek-V4 等前沿模型算子生产使用，精细控制 Shared Memory 切块与数据流水线）
  - **Helion**（Meta / PyTorch，高于 Triton 的自动调优 Tile DSL，向下编译到 Triton / CuTe / Pallas）
  - **cuTile**（NVIDIA，Tile IR 抽象 Tensor Core 与多级内存布局）与 **Gluon**（OpenAI，面向 Blackwell 等硬件的底层显式布局逃生舱）
  - **Pallas**（Google / JAX，面向 TPU VMEM/SMEM 与 GPU 的内核扩展）、**Exo 2**（MIT，用户可外部定义调度变换的 User-Schedulable Language）
  - **Slang**（NVIDIA / Khronos，模块化且原生支持自动微分的现代 GPU 着色/计算语言）、**AscendC**（华为昇腾 NPU 原生算子语言）
  - **Bend**（HigherOrderCO，基于交互组合子 HVM2 的全自动隐式大规模 GPU/CPU 并行语言，并探索形式化约束 `LAWS` 防 AI 生成错误）
- **现有基础设施的真实痛点**：
  1. **LLVM 对异构硬件“盲视”**：缺失多级显式片上内存模型（Global / SMEM / VMEM / TMEM / Scratchpad）、低精度数值（`fp8`/`bf16`/`f16`/`i4`）与矩阵指令支持零碎、`convergent`（SIMT 分支汇聚语义）只是打补丁式属性、国产/初创 NPU 几乎不可能进入 LLVM 上游。
  2. **MLIR 的复杂性反噬**：MLIR 试图通过“无限自定义方言（Dialects）”解决高层语义丢失，但带来了极高的学习曲线、方言碎片化、Pass 组合爆炸，以及 Mojo 等项目暴露出的泛型展开后 IR 暴涨 5~10x、编译巨慢的痛点，且底层最终仍受制于 LLVM 后端与厂商闭源驱动。

### 阵营 2：AI 原生 / Agent 时代应用与编排语言（2024–2026 新兴方向）
- **代表语言**：
  - **MoonBit**（明确面向 AI Agent + 云/边缘场景的现代强类型语言，避开复杂借用检查，极速增量编译，原生主打 Wasm / WasmGC / JS / Native 多目标）
  - **BAML**（BoundaryML，强类型 LLM Prompt 函数与结构化输出编译器，编译到多语言类型安全代码）
  - **DSPy**（Stanford，将 Prompt 管线声明式化并进行程序级自动编译优化）
  - **Jac / JacLang**（面向多 Agent 空间数据与 LLM 工作流的语言）
  - **AI Coding Agent 工作流本身**（Claude Code / Cursor / Antigravity 等高频自动生成并迭代验证代码）
- **现有基础设施的真实痛点**：
  1. **编译延迟直接扼杀 Agent 迭代闭环**：AI Agent 每分钟可能发起数十次“修改 → 编译 → 测试 → 修正”循环，LLVM 数秒至数十秒的构建延迟成为最大瓶颈。
  2. **沙箱执行与原生部署割裂**：AI 生成的代码往往需要先在 **WebAssembly（含 WasmGC）安全沙箱**中低成本运行，验证通过后再编译为 Native 或边缘固件，LLVM 对 WasmGC / WasmFX 的原生支持极度别扭。
  3. **结构化反馈缺失**：传统工具链缺乏确定性构建、函数级内容缓存和结构化语义验证入口。

### 阵营 3：现代内存安全 / 值语义 / 底层系统语言
- **代表语言**：
  - **Zig**（`comptime` 编译期求值 + 为摆脱 LLVM 慢编译而投入巨大精力自研原生后端）
  - **Odin**（数据导向、隐式上下文、游戏与图形开发主力）、**C3**、**Hare**（极简 C 替代）
  - **Hylo**（前身为 Val，**可变值语义 Mutable Value Semantics**，免生命周期标注实现局部推理与原地修改）
  - **Austral**（线性类型 + Capability 安全）、**Vale**（代际引用 Generational References）、**Carbon**（C++ 互操作演进）
- **现有基础设施的真实痛点**：
  1. **C ABI 降级被迫每门语言重造轮子**（Zig、Odin、Hylo、Carbon 全踩同一个坑）。
  2. **泛型/单态化导致 IR 膨胀与慢编译**（Rust、Zig、Mojo 共有顽疾）。
  3. **前端丰富的所有权/非逃逸/只读语义传不进后端**（LLVM `noalias` 语义脆弱且误编译历史包袱重）。
  4. **编译期执行（`comptime`）被迫独立造一套解释器**，与后端语义极易出现偏差。

### 阵营 4：代数效应 / 协程 / Actor / 并发与事务语言
- **代表语言**：
  - **Koka**（微软研究院，代数效应处理器 + Perceus 复用式引用计数）、**Effekt**、**Flix**
  - **Gleam**（1.0 稳定，静态类型函数式 Actor 语言，编译到 BEAM / JS）
  - **Verse**（Epic Games / Unreal，函数式 + 逻辑式 + 事务回滚 + 失败即控制流 `fallible`）
  - **Roc**（纯函数式 + Platform 副作用隔离 + 极速原生/Wasm 编译）
  - 以及 Rust / Swift / Zig / Go 的异步与协程生态
- **现有基础设施的真实痛点**：
  1. **保证尾调用（Guaranteed Tail Call）跨架构残缺**：代数效应 CPS、Actor 状态机、协程对称转移全依赖绝不爆栈的 `tailcall`，但 LLVM `musttail` 限制苛刻且各架构（尤其 Wasm 与嵌入式架构）实现支离破碎。
  2. **无原生栈切换 / 延续（Continuation）抽象**：LLVM 假定单一平坦 C 栈，导致协程、轻量线程与效应处理器只能靠高复杂度前端状态机变换或手写汇编蹦床，在 WasmFX 上更是与线性内存模拟栈剧烈冲突。
  3. **多值返回与冷热错误路径支持薄弱**：`Result<T, E>`、`fallible`、`(val, ok)` 极为高频，但在传统 C 调用约定下常被迫退化为内存栈传递。

### 阵营 5：托管内存 / 精确 RC / 形式化验证 / Wasm-First 语言
- **代表语言**：
  - **Lean 4**（编译型依赖类型函数式 + 交互式定理证明器，2024–2026 成为 AI 形式化数学与代码验证核心基础设施；采用精确 RC + 原地复用）
  - **MoonBit**、**Roc**、**Typst**（极速增量排版与脚本语言）、**Grain**
- **现有基础设施的真实痛点**：
  1. **GC Safepoint / StackMap 极其难用**：LLVM `gc.statepoint` 晦涩脆弱，且与 WasmGC 类型引用格格不入。
  2. **精确 RC（Perceus / Lean 4 / Swift ARC）缺少干净的效应标注与冷热拆分支持**：前端需要后端配合消除冗余成对操作并把慢路径（如释放递归）推入冷段以保护 I-Cache。
  3. **Wasm 不是普通寄存器机**：强制把结构化控制流（Wasm）和类型化 GC 引用硬塞进传统平坦寄存器机 IR，导致必须再套一层 Binaryen 做事后修补。

---

## 二、核心架构边界：三圈层模型（严防过度拟合！）

面对如此多元的语言需求，编译器基础设施最致命的陷阱只有两个极端：
- **极端 A（过度极简，如 QBE）**：只服务 C 子集，面对 GC、协程、AI 异构硬件、WasmGC 时无能为力，新语言只能重新造后端。
- **极端 B（大而全过度拟合，如 MLIR 方言失控 / LLVM 特例堆积）**：把 Tensor、GC、协程、Prompt、特定语言语义全塞进核心 IR，导致内核再度臃肿僵化，编译慢如蜗牛，不同语言互相拖累。

Kova 采用严格的 **「三圈层分离架构（Three-Ring Boundary Model）」**，配合 **三条准入铁律**，确保灵活性与简洁性兼得：

```mermaid
flowchart TB
    subgraph R3["Ring 3: Strictly OUTSIDE Kova（前端 / 领域编译器 / 运行时职责）"]
        direction LR
        F1["通用语言前端<br/>语法 / 类型 / 借用检查 / 宏 / 单态化"]
        F2["AI 应用与 Agent DSL<br/>BAML / DSPy / Prompt 优化 / 工作流图"]
        F3["高层张量与调度框架<br/>Triton / Helion / Exo 2 / 自动微分 / Tile 调度"]
        F4["语言专属运行时策略<br/>具体 GC 算法 / Actor 调度器 / 协程执行器"]
    end

    subgraph R2["Ring 2: Opt-In Composable Kova Modules（正交可选组件，零侵入）"]
        direction LR
        M1["kova-mod-gc<br/>Managed Ref · Safepoint · StackMap"]
        M2["kova-mod-coro<br/>栈切换原语 · 状态机拆分 · Delimited Cont"]
        M3["kova-mod-simt<br/>SIMT Convergent · Barrier Scope · Warp/NPU 降级"]
        M4["kova-mod-wasm<br/>结构化控制流重构 · WasmGC · WasmFX 桥接"]
        M5["kova-mod-comptime<br/>可嵌入 KIR 解释器 · Tier-0 JIT 引擎"]
    end

    subgraph R1["Ring 1: Kova Universal Core（极简、高速、永远稳定的正交内核）"]
        direction LR
        C1["Layer 0: Kova-ABI<br/>聚合 C ABI · 多值返回 · 保证尾调用 tailcc"]
        C2["Layer 1~2: KIR / LIR<br/>~60 Core Ops · Block-Args · AddrSpace · Alias/Effect · f16/bf16"]
        C3["Layer 3~4: KISLE + RA + Emit<br/>Target Pack (.ktpk) · Overlay · kova-tck · 函数级缓存/ICF"]
    end

    F1 --> R2
    F1 --> R1
    F2 -->|"编译产物 (Native / Wasm)"| R1
    F3 -->|"降级为 Kernel KIR + Target Overlay"| M3
    M1 --> R1
    M2 --> R1
    M3 --> R1
    M4 --> R1
    M5 --> R1
```

### 三条防过度拟合准入门槛（Gatekeeping Rubric）

任何新特性在考虑加入 **Ring 1（Core）** 之前，必须同时通过以下三关检验：

1. **普适性检验（Universality Test）**：
   它是否是横跨多种语言范式的**最小不可再分底层机制**？
   - *通过示例*：保证尾调用 `tailcall`（同时赋能函数式、代数效应、Actor、状态机、解释器）→ **进 Core**。
   - *拒绝示例*：“Perceus 引用计数复用算法”、“Tensor Core Swizzling 布局推断”、“LLM JSON Schema 校验” → **绝不进 Core**！
2. **零成本沉默检验（Zero-Cost Silence Test）**：
   如果一个纯 C 或 ESP32 裸机程序完全不使用该特性，它在内存布局、编译耗时、代码体积和 Target Pack 编写复杂度上是否付出 **0% 代价**？
   - 凡是会给不用它的语言带来额外运行时元数据或概念负担的（如 GC StackMap、协程状态机、SIMT 收敛分析、Wasm 结构化重构），**必须隔离在 Ring 2 可选组件中**，默认不加载、不运行。
3. **机制与策略分离检验（Mechanism vs. Policy Test）**：
   Kova 只提供**机制（Mechanism）**，永远不硬编码**策略（Policy）**：
   - 提供 `Safepoint + StackMap` 生成机制，绝不绑定标记清除/分代/压缩哪种 GC 策略；
   - 提供 `tailcall + stack_switch` 机制，绝不绑定 Go goroutine、Rust `Future` 还是 Koka Effect 的调度策略；
   - 提供多地址空间（SMEM/VMEM/IRAM）、低精度类型、Scoped Barrier 与 NPU/GPU Target Overlay 机制，绝不把 Triton/Helion 式的张量图调度器与 Auto-tuner 塞进编译器内核。

---

## 三、对 Kova Core（Ring 1）的 6 项「极小代价、极大红利」升级

调研近五年新语言后，我们发现只需在 **Ring 1 核心** 加入以下 **6 项极轻量的正交设计**（几乎不增加 IR 复杂度），就能一次性打通绝大多数现代语言的痛点：

| # | Core 轻量级能力 | 受益的新语言阵营 | 为何不会造成臃肿 / 过度拟合？ |
| :--- | :--- | :--- | :--- |
| **1** | **一等保证尾调用（`tailcall` + `tailcc`）** | Koka、Effekt、Roc、Gleam、Verse、协程对称转移、解释器、Wasm `return_call` | 仅需 1 条核心终结指令 + 1 个标准调用约定；所有 Target Pack 从 Day 1 纳入 `kova-tck` 必测项，彻底消灭跨架构不一致 |
| **2** | **多值返回 & 冷热分支提示（`hot`/`cold`）** | Rust/Zig `Result`、Odin `(v, ok)`、Verse `fallible`、Lean 4/Roc/Swift RC 快慢路径 | KIR 函数天然支持返回多标量元组；分支指令自带 2-bit 概率提示，直接驱动冷段拆分（Cold Splitting）与 I-Cache 优化 |
| **3** | **干净的别名域 / 非逃逸 / 效应标注** | Rust、Hylo (MVS)、Austral、Vale、Roc、Lean 4、Mojo | 替代 LLVM 混乱的几十个脆弱属性：仅保留显式 `alias_scope`、`noescape` 栈槽与正交效应集 `effect(pure/read/write/alloc/sync)`，可被 SMT 精确建模 |
| **4** | **低精度浮点槽位（`f16`/`bf16`）& 作用域屏障** | Mojo、Triton、TileLang、Slang、AscendC、ESP32-S3 PIE / 边缘 AI | 纳入标准类型位宽表，无硬件支持时由 Core Legalizer 自动升降级；`barrier(scope)` 对 CPU 退化为常规内存栅栏，对 GPU/NPU 精准映射 Warp/Block 同步 |
| **5** | **函数级内容去重（天然克制单态化爆炸）** | Rust、Zig、Mojo、C++ 泛型重度语言 + AI Agent 高频迭代 | 直接复用 Kova 内置的 SHA-256 函数级内容寻址缓存！泛型单态化产生的大量同构函数（如 `Vec<*A>` 与 `Vec<*B>`）在规范化 KIR 层即哈希命中，**编译一次、全局复用** |
| **6** | **同源可嵌入解释器 + Tier-0 JIT** | Zig (`comptime`)、Mojo 参数化编译期计算、AI Agent 极速沙箱校验 | 本就是 `kova-tck` 与 Tier-0 必需组件，只需以无全局状态库 API 暴露，前端即可零重复开发获得与后端语义 100% 一致的 `comptime` 引擎 |

---

## 四、Ring 2：五个高内聚正交可选组件（Opt-In Modules）

需要某项高阶范式能力的语言前端，显式组合对应的 Ring 2 模块（它们遵循稳定契约挂载在 KIR/LIR/MIR 的标准接缝上，不使用时零开销）：

1. **`kova-mod-gc`（托管内存与精确 GC 支撑）**
   - 面向：MoonBit、Go、Julia、JVM/CLR、未来托管 AI/脚本语言。
   - 能力：在 KIR 中引入受控 `gc_ptr`（作为独立地址空间/派生指针约束），提供统一的 Safepoint 插入 Pass、写屏障（Write Barrier）钩子，以及与架构无关的精确 **StackMap 二进制段**发射。
   - 边界：绝不内置堆分配器或 GC 回收器实现。

2. **`kova-mod-coro`（有栈协程、定界延续与精确 GC 兼容栈切换 — 明确拒绝 `llvm.coro.*` 反模式！）**
   - **深刻吸取 LLVM Coroutines (`llvm.coro.*`) 的惨痛教训**：
     Rust、Zig、Taut 等现代系统语言最终全部放弃/避开 `llvm.coro.*`，转而在语言前端/MIR 层自己实现无栈状态机，根因有三：
     1. *极度不灵活*：LLVM 在优化管线中段黑盒拆分（`CoroSplit`），锁死了帧布局与调度器接口，无法满足各语言对自定义 `Future`/M:N 调度头（如 Taut 64B `TautTask`）、借用/持锁/`mutate` 跨挂起静态检查以及精细取消路径的要求；
     2. *性能与体积差*：中端拆分干扰 SROA 与别名分析，经常把大量无需跨挂起的值塞进膨胀帧，且 `CoroElide` 堆消除启发式极不稳定；
     3. *精确 GC 与 RC 几乎无法正确处理*：黑盒拆出的不透明字节块帧丢失了类型指针元数据，与 `gc.statepoint` 根本无法良好组合，精确 GC 扫描和 Perceus RC 平衡极易出洞。
   - **Kova 的清晰双轨分工**：
     - **无栈协程（Stackless Async — 如 Taut / Rust / Zig）留在前端/语言 MIR（Ring 3）**：前端直接将 `async fn` 降级为**普通强类型状态机结构体 + `poll` 函数**送入 KIR！这样一来，挂起帧里的每个 GC 指针只是普通结构体字段（精确 GC 扫描零魔法），Perceus RC 与取消路径完全透明可验证；而 Kova Core 通过 **保证尾调用 `tailcall`（对称转移不爆栈）+ 激进 SROA/`noescape` 帧消除 + 紧凑跳转表 + `hot/cold` 冷热分支分离 + 循环回边轻量抢占/安全点轮询（relaxed load + cold branch，同时服务 Taut M:N 异步循环抢占、Go 抢占与 JVM/MoonBit GC 安全点！）** 让前端无栈协程跑出极致性能！
     - **`kova-mod-coro`（Ring 2）只做干净、精确 GC 友好的有栈切换与延续原语**：专为需要真正有栈协程/代数效应/绿色线程的语言（Go、Koka、OCaml 5、WasmFX）提供极简 `stack_create` / `stack_switch` / `cont_resume` 底层机制，原生与 `kova-mod-gc` 的 StackMap 栈帧链式遍历无缝协作，在 Wasm 上直接映射 WasmFX。

3. **`kova-mod-simt`（异构 GPU / NPU / AI Kernel 底层支撑）**
   - 面向：Triton、TileLang、cuTile、Slang、Mojo、AscendC、自研 NPU/DSP 编译器后端。
   - 能力：
     - **SIMT 收敛控制流分析（Uniformity & Convergence Analysis）**，确保 `aegraph` 和 CFG 优化绝不会破坏 Warp 级 `shuffle` / `barrier` 同步语义；
     - 显式异步 DMA 拷贝与片上多级 Scratchpad/SMEM 内存属性传递；
     - 配合 **GPU / NPU Target Pack（PTX / AMDGCN / SPIR-V / 自定义 NPU ISA）** 产出最终内核二进制。
   - **明确划界**：高层矩阵切块（Tiling）、循环自动调度（Exo/TVM）、自动微分（AD）和 Auto-tuning 留在 **Ring 3（前端或未来独立的伴生上层库）**，**绝不把 Kova 变成臃肿的第二个 MLIR**！

4. **`kova-mod-wasm`（WebAssembly 一等虚拟架构管线）**
   - 面向：MoonBit、Roc、Gleam、Typst、AI Agent 沙箱运行时。
   - 能力：承认 Wasm 不是平坦寄存器机——在 LIR 之后直接分流至专属轻量降级链（结构化控制流重构 Relooper/Stackifier + 虚拟栈局部槽分配 + 可选透传 WasmGC 类型引用与 WasmFX 延续指令），避免先降级成假寄存器再由 Binaryen 二次修补的双重损耗。

5. **`kova-mod-comptime`（编译期求值与增量工作台接口）**
   - 面向：Zig、Mojo、现代自研语言前端、AI Agent 开发闭环。
   - 能力：将 KIR 参考解释器、Tier-0 内存 JIT 与结构化 JSON/Binary 诊断和 IR 缓存协议封装为可嵌入库，让前端用同一套底层引擎统一驱动编译期计算、热重载与增量编译。

---

## 五、刻意坚守的 Non-Goals（Kova 明确「不做」什么）

架构的清晰度，一半取决于“做什么”，另一半取决于**坚定地拒绝做什么**：

1. **不做第二个 MLIR（拒绝无限方言扩张）**：
   Kova 只维护**一套**精简、稳定、文档完备、所有优化器与后端都深度理解的 KIR。领域特定优化（Tensor 融合、借用检查、SQL 计划、Prompt 编排）属于前端或独立上层库，降级后再进入 Kova。
2. **不做 AI Prompt / Agent 框架（如 BAML / DSPy 的语义层）**：
   这类语言的核心是自然语言模板、结构化采样与评测循环，Kova 仅通过「极速增量编译 + 跨 Native/Wasm 沙箱交付」服务它们的编译后执行层。
3. **不做语言绑定型运行时，也不做黑盒中端协程拆分（No Embedded Runtime Policy & No `llvm.coro.*`）**：
   不捆绑任何特定 GC、特定 Async Executor、特定标准库或异常处理 ABI 政策；**坚决拒绝 LLVM 式的黑盒不透明中端协程拆分**——无栈状态机归前端类型化降级，Kova 只提供极致高速的通用底座机制与可选的精确 GC 兼容栈切换原语。
4. **不牺牲嵌入式 / 裸机一等体验**：
   任何 Ring 2 模块都不得破坏「零运行时依赖编译到 64KB Flash 的 ESP32/MCU」这一底线能力。
