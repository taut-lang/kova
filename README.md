# Kova

> **项目名**：`Kova`（源于 *kovati*「锻造」与 *kova*「坚实」，已确认）
> **定位**：面向现代多架构、异构硬件与新一代编程语言（系统语言 / AI 算子与边缘推理 / 托管与函数式 / Wasm 沙箱）的模块化、高速、可插拔编译器基础设施。

---

## 为什么启动 Kova？

LLVM 在过去二十年奠定了现代编译器生态的基石，但它的架构建立在 2000 年代初的 C++ 面向对象范式与单体仓库（Monorepo）协作模式之上。发展至今，四个结构性病灶已很难通过局部修补根治：

1. **臃肿（Bloat）**：指针追踪式 C++ 对象图、三套并存的指令选择框架（SelectionDAG / FastISel / GlobalISel）、半声明半 C++ 补丁的 TableGen、动辄数万至十万行代码的单架构后端。
2. **缓慢（Slow Compilation）**：缓存极不友好、Pass 管线反复全图扫描与分析失效、`LLVMContext` 单线程锁死、`-O0` 与 `-O2` 之间的编译速度鸿沟。
3. **跨架构不一致（Cross-Arch Divergence）**：不同架构走不同选指路径；C ABI 降级被迫散落在 Clang/rustc/Zig 等各个前端重复实现；边缘架构的合法化（Legalization）与语义边界缺乏系统验证。
4. **硬件支持困难（The "ESP / Xtensa" Problem）**：没有稳定的 out-of-tree Target ABI，硬件厂商陷入「维护下游 fork 每周炸一次，还是苦等 5~7 年进上游」的死锁；同时，核心 IR/后端隐含「平坦 32/64 位冯·诺依曼正交寄存器机」假设，对窗口寄存器、字面量池、Harvard 内存空间、硬件循环、可配置扩展指令集极度不友好。

---

## Kova 的核心破局思路（TL;DR）

| 痛点 | Kova 的第一性原理设计 |
| :--- | :--- |
| **臃肿** | 数据导向平坦 Arena IR（SoA + `u32` 句柄）、Block-Parameter SSA（彻底取消 Phi）、**单一统一管线**（绝不再裂变多套 ISel） |
| **缓慢与跨平台构建难** | 函数级天然无锁并行、Arena 批量回收、分级编译（Tier 0 直通 / Tier 2 `aegraph`）、内容寻址缓存、**内置内存直通增量链接器（`kova-link`）** + **`.ktpk` × `.kplat` 极简符号桩 + 按需 `kova-builtins.kbc`**，零外部工具链一键全平台交叉编译 |
| **各 Arch 不一致** | **内置声明式 ABI 引擎**（前端不再写 Target ABI 降级）、**能力驱动统一 Legalizer**、`.kisa` 操作语义驱动 SMT 规则校验 + 自动功能仿真器（`kova-tck`） |
| **硬件支持困难** | **Out-of-Tree First 的 Target Pack（`.ktpk`）** + **可组合指令集 Overlay**（如 `riscv32 + esp-pie`、`xtensa-core + windowed + density`）+ 原生支持非标准硬件原语（多地址空间、窗口寄存器、常量池 Island、硬件循环）+ 跨平台 Wasm 沙箱逃生钩子 |
| **多范式语言演进（防过度拟合）** | **三圈层边界模型**：极简正交 Core（Ring 1：含保证尾调用、多值返回、低精度浮点与作用域屏障、函数级去重）+ 按需零侵入组件（Ring 2：`gc`/`coro`/`simt`/`wasm`/`comptime`）+ 严守上层界线（Ring 3：不做第二个 MLIR，不内置语言策略） |

---

## 设计文档导航

本项目目前处于 **Phase 0：架构反思与设计收敛期**。请按顺序阅读以下设计文档：

1. [00-vision-and-diagnosis.md](docs/00-vision-and-diagnosis.md) — **问题诊断与设计铁律**：对 LLVM 四大核心病灶的深度工程根因剖析，以及 Kova 的六条不可妥协架构原则。
2. [01-architecture-overview.md](docs/01-architecture-overview.md) — **整体分层架构**：`Kova-ABI -> KIR -> LIR -> MIR -> Emit` 单管线架构、横向对比（LLVM / Cranelift / QBE / TPDE）、并发与增量缓存模型。
3. [02-ir-and-optimization.md](docs/02-ir-and-optimization.md) — **数据导向 IR 与分级优化**：平坦 SoA 内存布局、Block-Parameter SSA、多地址空间语义、Poison/Freeze 模型、Tier 0~3 优化与 `aegraph` 设计。
4. [03-target-pack-and-hardware.md](docs/03-target-pack-and-hardware.md) — **Target Pack 与硬件可插拔体系**：`.ktpk` 结构、`.kisa`/`.kisle` 声明式描述、Overlay 扩展机制，以及 **ESP32 / Xtensa 端到端架构压力测试**。
5. [04-abi-and-consistency.md](docs/04-abi-and-consistency.md) — **跨架构一致性与可验证性**：内置 `Kova-ABI` 引擎、能力驱动 Legalizer、基于操作语义的 SMT 校验与 Target Conformance Kit（`kova-tck`）。
6. [05-decisions-and-open-questions.md](docs/05-decisions-and-open-questions.md) — **关键架构决策议题（待讨论）**：需要共同拍板的核心方向性决策（定位、宿主语言、优化/速度权衡、插件机制、前端桥接、MVP 目标架构、Ring 2 组件优先级）。
7. [06-language-landscape-and-boundaries.md](docs/06-language-landscape-and-boundaries.md) — **近五年新语言全景调研与三圈层边界（2021–2026）**：覆盖 AI 算子/异构（Mojo/Triton/TileLang/Helion/cuTile/Slang/Bend）、AI 原生/Agent（MoonBit/BAML/DSPy）、现代系统/效应/Wasm 语言（Zig/Hylo/Koka/Roc/Lean 4/Verse）的后端诉求与严格防过度拟合边界。
8. [07-taut-synergy-and-self-hosting.md](docs/07-taut-synergy-and-self-hosting.md) — **与 Taut 的双向赋能、内置高速链接与宿主实现评估**：以 `taut-lang/taut`（已对齐最新 `D-16`/`D-18`）为一号标杆用户的需求映射与防腐边界、Taut 形式化验证对 Kova 的 5 大赋能，以及用纯 Taut 实现 Kova 的工程可行性与 3 天探针门禁。
9. [08-cross-compilation-and-linking.md](docs/08-cross-compilation-and-linking.md) — **零配置跨平台编译与内置增量链接**：`.ktpk`（架构包）× `.kplat`（KB 级 OS/板级符号桩）正交解耦、`kova-link` 内存直通增量链接（ELF/Mach-O+ad-hoc签名/PE-COFF/Wasm）、以及按需即时编译的 `kova-builtins.kbc`（消灭 `compiler-rt` 地狱）。
10. [09-phase0.5-spike-report.md](docs/09-phase0.5-spike-report.md) — **Phase 0.5 宿主就绪度探针实测报告（4/4 全绿）**：16B 紧凑 `List[InstData]` 1.05ms/1M 构建 + 0.68ms/1M 验证、8 核 8.3× 并行、0 符号泄漏 `--lib shared` / `--no-runtime`、Apple Silicon `MAP_JIT` 14.6 µs 零拷贝执行 + 100% L0Fast 位域无重叠证明。
11. [10-per-layer-formal-verification.md](docs/10-per-layer-formal-verification.md) — **逐层形式化验证蓝图**：三轨分层验证体系（Taut 静态证明 + 规则离线 AOT 证明 + 极小 Post-Pass 校验器），实现 Layer 0 ~ Layer 4.5 全栈高可信且零拖慢日常编译。
12. [docs/spec/kir-v0.1.md](docs/spec/kir-v0.1.md) — **KIR v0.1 正式规范**：16B 定长指令、块参数 SSA、调用约定（含 `stdcall`/`win64`/`sysv`/`tailcc`）、核心操作码表与 `.kbc` 二进制格式。
13. [docs/spec/target-contract-v0.1.md](docs/spec/target-contract-v0.1.md) — **Target Contract v0.1 正式规范**：`.ktpk` 目标包二进制结构、`TargetCaps`、`AbiSpec`、KISLE 规则表、统一 MIR 与逐层验证门禁。
14. [roadmap.md](docs/roadmap.md) — **演进路线图**：Phase 0 / 0.5 / 1 / 2（`AArch64` 原生 JIT 与零警告 Mach-O `.o`）均已跑通，即将进入 Phase 3（`ESP32/Xtensa` & `RISC-V Overlay`）。
