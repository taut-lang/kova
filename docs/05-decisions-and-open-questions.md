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

| 语言 | 优势 | 劣势 / 风险 |
| :--- | :--- | :--- |
| **Rust（推荐候选 1）** | 极佳的代数数据类型（enum/match）与内存布局控制（Arena/SoA）、零成本抽象、成熟的 Wasmtime/Wasmi 嵌入生态（支撑 `hooks.wasm`）、单二进制分发、天然防并发数据竞争 | 编译器自身构建速度略慢于 Go/Zig；借用检查器对图/链表类结构有门槛（但 Kova 采用 Flat Index Arena，恰好完全规避了 Rust 生命周期痛点！） |
| **Zig（推荐候选 2）** | 极致的底层内存布局与 Arena 控制、`comptime` 元编程强、自身编译极快、内置交叉编译与 C 互操作无敌 | 语言仍在 1.0 前演进；Wasm 运行时与 SMT 绑定生态不如 Rust 成熟 |
| **Go** | 开发极快、并发极简、编译极快 | GC 对超高吞吐 Arena 编译器存在尾延迟与内存开销，缺乏零开销泛型值类型控制，嵌入式/C 库链接（作为 `libkova` 被其他编译器调用）较笨重 |
| **C++20/23** | 与现存编译器/SMT 库零胶水对接 | 构建系统复杂、内存安全心智负担重，容易重蹈 LLVM 的工程演进覆辙 |

> **初步建议**：**Rust**（结合 Index-based Flat Arena 避开生命周期摩擦）或 **Zig**（如果极度看重零依赖 C 库输出与极速自举构建）。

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

> **初步建议**：Phase 1~3 紧盯 **Ring 1 Core + `kova-mod-comptime`（顺带零成本产出）**；Phase 4~5 根据首要用户场景优先解锁 **`kova-mod-wasm`（AI Agent 沙箱 / 现代多目标）** 或 **`kova-mod-simt`（异构 AI 算子/边缘 NPU）**。

---

## Decision 8：启动节奏确认（命名已定为 `Kova`）

- [x] **项目命名已确认为 `Kova`**（目录 `/Users/lijie/source/cpunion/kova`，CLI `kova`，文本 IR `.kir`，二进制 IR `.kbc`，目标包 `.ktpk`）。
- **推进节奏待确认**：
  1. 先继续深挖冻结 `KIR v0.1`、`KISA/KABI/KISLE v0.1` 与 `Target Contract v0.1` 详细规范文档，再开始写代码；还是
  2. 拍板宿主语言与核心决策后，立刻启动 Phase 1（写 KIR Flat Arena + 解析器 + 验证器 + 参考解释器代码原型），用真实代码反哺并打磨后续规范？
