# 05. 关键架构决策议题（ADRs & Open Questions）

在编写第一行核心代码前，以下 **高杠杆架构决策**会深刻决定 Kova 未来几年的工程走向、代码复杂度与生态落地路径。每项已附上方案对比与初步倾向，欢迎逐项讨论拍板。

---

## Decision 1：项目定位与第一阶段主战场（Primary Wedge）

编译器基础设施如果没有清晰的“切入楔子（Wedge）”，极易贪大求全陷入泥潭。

- **选项 A（通用系统语言现代后端）**：
  面向自研语言（或 Rust/Zig/C 子集），主打「比 LLVM 快 10x 的开发体验 + 接近 `-O2` 的发布性能 + 无痛跨架构 + 嵌入式一体支持」。
- **选项 B（嵌入式 / MCU / 定制 RISC-V & Xtensa 硬件优先）**：
  直接切入 LLVM 最痛的薄弱地带——以 ESP32（Xtensa + RISC-V）与定制 MCU/DSP 为首发样板，主打 `-Oz` 极小体积、可组合 Overlay、树外秒级支持新芯片。
- **选项 C（LLVM IR 极速/嵌入式替代后端）**：
  直接消费 LLVM IR（或子集）作为输入，前端完全复用现有 Clang/rustc，Kova 专注取代 LLVM 臃肿的后端（SelectionDAG/MIR/MC）。

> **初步建议**：采用 **A + B 融合架构设计**，前期优先以 **独立干净的 KIR + 自研极简前端/测试前端 + 可选 LLVM IR 子集导入器** 启动。原因：若直接绑定 LLVM IR 作为主 IR，会被 LLVM 的历史包袱（`undef`、缺失 ABI 抽象、庞杂 intrinsic、奇异类型）拖回泥潭；但提供一个轻量 `llvm2kir` 转换器可以借力大量现有测试基准。

---

## Decision 2：宿主实现语言选择（Host Implementation Language）

结合 [07-taut-synergy-and-self-hosting.md](07-taut-synergy-and-self-hosting.md) 对 `taut-lang/taut`（`v0.4.0`）的实测盘点，核心候选调整为 **Taut（强推荐候选 1）** 与 **Rust（稳健候选 2）**：

| 语言 | 优势 | 劣势 / 风险 |
| :--- | :--- | :--- |
| **Taut（推荐候选 1，带 3 天 Spike 门禁）** | **降维级差异化优势**：L0 零标注消除平坦 Arena 边界检查、`linear record` 静态锁死 IR 阶段门禁、`BvBoundsUnsat` 校验指令位图与重定位不溢出、`decreases`/`@verify.model_check` 证明 Pass 终止性、零依赖复用 6-Theory Proof Kernel 彻底闭环 Taut 最后一个编译后端 TCB；且实测 1.12× Clang `-O3`、支持非装箱 `List[PodRecord]` 与多线程、可 `@ffi.export` 导出 `libkova.a`，远期可实现 **0% Rust / 0% LLVM 全栈自举** | 需锁定 pinned 稳定版 `taut` 规避“双变量调试”；JIT 内存页与 Wasm 沙箱宿主需 ~300 行极薄 C shim；外部社区贡献核心门槛较高（但外部厂商仅写 `.kisa`/`.kisle`/`hooks.wasm`、前端仅调 `libkova.h`，核心语言完全解耦） |
| **Rust（推荐候选 2）** | 极佳的代数数据类型与内存布局控制、Wasmtime 生态零胶水嵌入、直接融入 Taut 当前 Rust 编译器 Workspace（零 FFI）、社区熟悉度最高 | 无法在编译期零开销静态证明 Arena 越界消除、位图范围、Pass 终止性与管线线性状态机；最终仍残留 Rust 工具链依赖，无法实现 Taut 全栈自举 |
| **Zig** | 极致的底层内存布局、`comptime` 强、交叉编译无敌 | 1.0 前变动频繁、无形式化证明与 Wasm 生态优势 |
| **Go / C++20** | Go 开发快；C++ 与旧生态零胶水 | Go GC 对超高吞吐 Arena 与 `libkova.a` 嵌入不利；C++ 易重蹈 LLVM 安全与构建泥潭 |

> **初步建议**：优先走 **「Phase 0.5：3 天 Taut Host Readiness Spike」**（实测 100 万指令 Flat Arena 零泄漏吞吐、多线程扩展、`libkova.a` 跨 C/Rust FFI 链接、Apple Silicon `MAP_JIT` 执行）。4 项探针全绿即坚定采用 **纯 Taut + 极薄系统 C shim** 实现 Kova，将 **Taut 作为一号标杆用户 + 实现语言**，同时严格通过双前端 CI（Taut + 独立 C/KIR 测试套）防止任何过拟合！

---

## Decision 3：峰值性能 vs 编译速度的目标甜点（Perf / Speed Trade-off）

- **选项 A（务实甜点，推荐）**：
  - Tier 0 (`-O0`)：**15x~25x 快于 LLVM `-O2`**，用于日常开发与 JIT；
  - Tier 2 (`-O2`)：**5x~8x 快于 LLVM `-O2`**，代码执行性能达到 LLVM `-O2` 的 **92%~96%**，代码体积（`-Oz`）力争**优于或持平 LLVM `-Oz`**；
  - **刻意放弃**最重、ROI 最低的 5% 极端优化（如超复杂 Polyhedral 循环嵌套重组、数百条启发式特化自动向量化），把 80% 架构复杂度直接砍掉。
- **选项 B（追求极致峰值对标 LLVM `-O3`）**：
  构建全套重型循环优化与自动向量化器，工程周期和代码体量会上升一个数量级。

> **初步建议**：**选项 A**。对 95% 的系统编程、嵌入式与开发工作流而言，“快 8 倍构建 + 95% 峰值性能 + 极致代码尺寸”是压倒性的综合体验优势；且未来如有需求，Tier 3 仍可渐进加码。

---

## Decision 4：Target Pack 逃生钩子（Escape Hatch）机制

声明式 `.kisa`/`.kabi`/`.kisle` 能覆盖 90%~95% 的架构逻辑，剩下的 5%~10%（硅片勘误、极奇异 VLIW 打包、特化调度）如何加载？

- **选项 A（纯声明式 + Wasm Component 沙箱，Tier-1 可选原生静态内联）**：
  第三方树外包 100% 跨平台、安全隔离、无 ABI 碎片；官方 Tier-1 目标（`aarch64`/`x86_64`/`riscv64`）编译期直接链接同一套 Trait 实现，零沙箱开销。
- **选项 B（稳定 C ABI 动态库 `.so`/`.dylib`/`.dll`）**：
  零运行开销，但硬件厂商必须为 macOS/Linux/Windows × x64/arm64 交叉编译并分发 6 份宿主机插件二进制。
- **选项 C（纯声明式 + 内置脚本 DSL，禁止二进制插件）**：
  最简单安全，但遇到极端硬件奇异性（如某种未预料到的硬件勘误）时可能被表达力卡死。

> **初步建议**：**选项 A**。它是目前唯一能同时兼顾「厂商发一个包全平台通吃」和「不被表达力卡死」的现代方案。

---

## Decision 5：前端接入与生态冷启动策略

Kova 本身是后端/中端基础设施，需要前端来验证和产生真实价值：

- **选项 A**：内置一个极简 C 子集前端（或对接已有小型语言前端，如你正在做的自研语言项目）做垂直端到端闭环；
- **选项 B**：优先做一个 **LLVM IR 子集 -> KIR 导入器（`kova-import-llvm`）**，立刻就能用 Clang/rustc 编译真实 C/Rust 代码跑 benchmark 和硬件烧录验证；
- **选项 C**：同时做「极简类 C 测试前端（用来测 `Kova-ABI`，因为 LLVM IR 已经把 ABI 降级毁掉了！）」+「`llvm2kir`（用来跑大型性能基准）」。

> **初步建议**：**选项 C**。注意一个微妙但关键的事实：**如果只测 `llvm2kir`，就测不到 Kova 最核心的优势之一（`Kova-ABI`）**，因为 LLVM IR 里的 ABI 已经被 Clang 提前降级破坏了。所以至少需要一个小前端或 `KIR+ABI` 高层测试语言来直连 Layer 0。

---

## Decision 6：MVP 阶段首批验证架构组合（Anti-Bias Triad）

经验教训：如果前期只做 `x86_64` 或只做 `aarch64`，隐性假设会在半年内固化到整个代码库里，之后再加嵌入式架构就会重演 LLVM 的惨剧。

> **初步建议：从 Phase 2~3 就强制采用「反偏见铁三角（Anti-Bias Triad）」并行验证**：
> 1. **`aarch64`**（现代 64-bit 正交 RISC，且在当前 macOS 本机可直接编译、运行、测真实基准性能与系统 C ABI）；
> 2. **`xtensa-esp32`**（32-bit 嵌入式极限压测：窗口寄存器、负偏移 `L32R` 字面量池、16/24-bit 密度指令、Harvard IRAM 约束、硬件循环）；
> 3. **`riscv32/64` + 扩展 Overlay**（验证模块化 ISA 扩展叠加机制：`rv32i` + `m` + `c` + 自定义厂商扩展）。

问题：是否认可这个三架构组合作为 MVP 验证集？是否需要把 `x86_64` 提前到首批，还是放在 Phase 4？

---

## Decision 7：Ring 2 正交可选组件的建设优先级（结合近五年新语言调研）

依据 [06-language-landscape-and-boundaries.md](06-language-landscape-and-boundaries.md)，Kova 严格把高阶范式支撑隔离为 5 个零侵入的 Ring 2 可选模块。在 Ring 1（Core MVP）跑通后，你最希望优先孵化哪 1~2 个 Ring 2 模块？

- **`kova-mod-comptime`**：把 KIR 解释器 + Tier-0 JIT 暴露为可嵌入库，直接服务 Zig/Mojo 风格 `comptime` 与 AI Agent 极速执行/验证闭环（研发边际成本最低，因为解释器本就是 `kova-tck` 必需品）。
- **`kova-mod-wasm`**：面向 MoonBit/Roc/AI Agent 沙箱的一等 Wasm 后端管线（结构化控制流 + TailCall + 可选 WasmGC）。
- **`kova-mod-gc`**：一等精确 GC Safepoint / StackMap 发射（服务托管型现代语言）。
- **`kova-mod-coro`**：无栈状态机拆分 + 跨架构栈切换 / 代数效应延续原语（服务 Koka/Rust/Zig async/Actor）。
- **`kova-mod-simt`**：SIMT 收敛分析 + 异步 DMA/多级片上内存 + GPU/NPU Target Pack（服务 AI 算子与异构加速器）。

> **初步建议**：Phase 1~3 紧盯 **Ring 1 Core（含 `kova-link` 内置高速链接）+ `kova-mod-comptime`（顺带零成本产出）**；若以 **Taut 作为一号标杆用户**，Phase 4 优先解锁 **`kova-mod-wasm` + `kova-mod-simt`（共享统一 CFG Structurizer，一次性接管 Wasm32/64 与 Metal/CUDA/SPIR-V/WGSL/ROCm GPU 底层发射）**！

---

## Decision 8：启动节奏确认（命名已定为 `Kova`）

- [x] **项目命名已确认为 `Kova`**（目录 `/Users/lijie/source/cpunion/kova`，CLI `kova`，文本 IR `.kir`，二进制 IR `.kbc`，目标包 `.ktpk`）。
- **推进节奏待确认**：
  1. 先继续深挖冻结 `KIR v0.1`、`KISA/KABI/KISLE v0.1` 与 `Target Contract v0.1` 详细规范文档，再开始写代码；还是
  2. 拍板宿主语言与核心决策后，立刻启动 Phase 1（写 KIR Flat Arena + 解析器 + 验证器 + 参考解释器代码原型），用真实代码反哺并打磨后续规范？
