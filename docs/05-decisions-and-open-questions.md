# 05. 关键架构决策议题（ADRs & Open Questions）

本文记录 Kova 的核心架构决策状态：**已敲定项**标记为 `[DECIDED]`，**待进一步拍板项**标记为 `[OPEN]`，供持续对齐与迭代冻结。

---

## 已敲定基础架构决策（Confirmed Baseline）

- **[DECIDED] 项目命名**：**`Kova`**（目录 `/Users/lijie/source/cpunion/kova`，CLI `kova`，文本 IR `.kir`，二进制 IR `.kbc`，目标包 `.ktpk`）。
- **[DECIDED] 一号标杆用户与宿主实现路线**：以 **`taut-lang/taut`** 作为 Kova 一号标杆用户（同时保持 KIR/ABI/Target Contract 100% 语言无关，由双前端 CI 防腐）；宿主实现锁定 **pinned 稳定版 Taut**，并先执行 **Phase 0.5（4 项 Host Readiness Spike 门禁）**，探针全绿即坚定采用 **纯 Taut + 极薄系统 C shim** 实现 Kova，充分发挥 Taut L0~L3 形式化验证与最终全栈自举红利。
- **[DECIDED] 双向 FFI 与声明式 C-ABI 桥接 Pass（`kova-abi-bridge`）**：Layer 0 除原生 C ABI 降级外，内置双向 C-ABI 桥接合成 Pass，允许语言内部保持极速私有 ABI，在导入/导出/C 回调边界自动合成零样板 Thunk + 可选边界钩子，并单源生成 `.h` 与结构化 ABI 元数据。
- **[DECIDED] 拒绝 `llvm.coro.*` 黑盒协程拆分反模式**：无栈协程状态机降级留在前端/语言 MIR（天然精确 GC 友好、RC 平衡可证、调度头完全灵活）；Kova Core 通过保证 `tailcall` + SROA 帧消除 + `hot/cold` 跳转表 + 循环回边轻量抢占/安全点轮询提供极致底座；Ring 2 `kova-mod-coro` 仅聚焦精确 GC 兼容的有栈切换与定界延续原语。
- **[DECIDED] 内置高速增量链接器与零配置跨平台编译体系（`kova-link` + `.ktpk` × `.kplat` + `kova-builtins.kbc`）**：Kova 从 Day 1 即为通用交叉编译器——内存直通免 `.o` 落盘、函数级增量修补、默认 GC-Sections/ICF、KB 级 OS/板级符号桩（Linux glibc 版本桩 / Windows `.def` / macOS `.tbd` + 内置 ad-hoc 签名 / MCU 声明式内存表）与按需即时编译的便携 `kova-builtins.kbc`（消灭 `compiler-rt` 依赖），详见 [08-cross-compilation-and-linking.md](08-cross-compilation-and-linking.md)。

---

## Decision 1 [OPEN]：外部前端冷启动与双前端防腐策略

- 已确认 **Taut** 为一号主干接入前端；为防止 Kova 向 Taut 隐性过拟合，第二条验证通道如何选择？
  - **选项 A（推荐）**：同时维护一个极简 **独立 C 子集 / 原始 KIR 测试前端**（用来验证 `Kova-ABI` 与 `kova-abi-bridge` 对纯 C 生态的独立完备性），在 Phase 4 后再按需补轻量 `llvm2kir` 子集导入器借力外部基准。
  - **选项 B**：在早期就同步投入 `llvm2kir` 导入器（注意：LLVM IR 已丢失原始 C ABI，仍需单独的 C/KIR 测试测 Layer 0）。

---

## Decision 2 [DECIDED -> Gated by Phase 0.5 Spike]：宿主实现语言

> 已确定方案：**Pinned 稳定版 Taut（通过 Phase 0.5 四项探针门禁后正式定型）+ 极薄系统 C shim（`MAP_JIT`/Wasm 宿主胶水）**；若某项探针发现 Taut 缺口，则定向反哺修复 Taut 后再进 Phase 1，仅在出现无法短期解决的结构阻塞时才回退至 Rust 备选。完整对比见 [07-taut-synergy-and-self-hosting.md](07-taut-synergy-and-self-hosting.md)。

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

## Decision 8 [OPEN]：下一步立刻推进的动作

- [x] 项目命名（`Kova`）、宿主路线（Taut + Phase 0.5 Spike）、C-ABI Bridge、`kova-link` 与协程边界已定型。
- **待你拍板下一步先后顺序**：
  1. **路线 A（规格先行）**：先把 `KIR v0.1`、`KISA/KABI/KISLE v0.1` 与 `Target Contract v0.1` 写到精确可实现级别，再跑 Phase 0.5 Taut 探针；
  2. **路线 B（探针先行，推荐）**：先立刻跑 **Phase 0.5 的 4 项 Taut Host Readiness Spike**（用真实编译器/基准结果验证底盘零盲区），同时顺手沉淀 `KIR v0.1` 内存结构体与规范！
