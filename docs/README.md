# Kova 文档导航（Documentation Index）

> **当前版本**：`kova 1.3.4`（100% 纯 Taut 实现，零 C 胶水） · **官网**：[taut-lang.github.io/kova](https://taut-lang.github.io/kova/)

本目录收录 Kova 编译器基础设施的**正式规范**、**架构设计文档**与**决策/路线图记录**，全部已与 `v1.3.4` 实际代码库对齐。

---

## 一、正式规范（Normative Specifications）

| 文档 | 内容摘要 |
| :--- | :--- |
| [spec/kir-v0.1.md](spec/kir-v0.1.md) | **KIR v0.1 正式规范**：16B 定长指令、块参数 SSA、类型与地址空间、四维正交 ABI、`OP_INTRIN`/`OP_TARGET_OP`/`OP_ASSUME`/`OP_ASSERT`、验证不变量与 `.kbc` 二进制格式 |
| [spec/target-contract-v0.1.md](spec/target-contract-v0.1.md) | **Target Contract v0.1（`.ktpk v4`）**：128-bit 能力位掩码、`AbiSpec`、4 类寄存器银行（`GPR/FPR/VEC/PRED`）、KISLE 规则表、`CiscEncDesc`、统一 MIR 与 6 层验证门禁 |
| [spec/v1.0-stability.md](spec/v1.0-stability.md) | **v1.x 稳定协议与兼容承诺**：冻结 `.kir`/`.kbc`/`.ktpk`/`KMIR`/`.kpgo`/`KSM0`/SPIR-V 线缆格式、`libkova` C-ABI `>= 700`（12 导出）与三圈层质量门禁 |

---

## 二、核心架构与设计指南（Architecture Guides）

| 编号 | 文档 | 核心主题 |
| :---: | :--- | :--- |
| `00` | [00-vision-and-diagnosis.md](00-vision-and-diagnosis.md) | **愿景与根因诊断**：为什么重写而非修补 LLVM，以及 Kova 的六条架构铁律 |
| `01` | [01-architecture-overview.md](01-architecture-overview.md) | **整体分层架构**：`Kova-ABI -> KIR -> LIR -> MIR -> Emit/kova-link` 单管线、并发与内容寻址缓存、三圈层边界 |
| `02` | [02-ir-and-optimization.md](02-ir-and-optimization.md) | **数据导向 IR 与分级优化**：16B 平坦 Arena、Block-Parameter SSA、Poison/Freeze、AEGraph 与四阶段单调管线 |
| `03` | [03-target-pack-and-hardware.md](03-target-pack-and-hardware.md) | **Target Pack 与硬件一等支持**：Out-of-Tree `.ktpk`、可组合 Overlay、以及 ESP32/Xtensa 异构压测 |
| `04` | [04-abi-and-consistency.md](04-abi-and-consistency.md) | **跨架构一致性与验证**：内置 `Kova-ABI` 引擎、能力驱动 Legalizer 与 6 引擎 `kova-tck` |
| `06` | [06-language-landscape-and-boundaries.md](06-language-landscape-and-boundaries.md) | **现代语言全景与三圈层边界**：防过度拟合、Ring 1/2/3 准入准则 |
| `07` | [07-taut-synergy-and-self-hosting.md](07-taut-synergy-and-self-hosting.md) | **与 Taut 双向赋能与自举落地**：防腐隔离、形式化赋能、纯 Taut 实现与 Stage-0/Stage-1 比特级自举 |
| `08` | [08-cross-compilation-and-linking.md](08-cross-compilation-and-linking.md) | **零配置跨平台编译与 `kova-link`**：`.ktpk` × `.kplat`、内存直通静态/动态链接与 `kova-builtins.kbc` |
| `10` | [10-per-layer-formal-verification.md](10-per-layer-formal-verification.md) | **逐层形式化验证与 `kova check`**：三轨分层验证、Lean 4 2,077 定理（8 模块）、多块内存 Alive2 `QF_ABV` 与三档跨语言 UB 审计 |
| `11` | [11-isa-extensions-and-intrinsics.md](11-isa-extensions-and-intrinsics.md) | **ISA 扩展、便携原语与正交 ABI**：4 层 ISA 扩展、`OP_INTRIN`/`OP_TARGET_OP`/`@target_dispatch` 与 `ctx(0..3)`/`preserve(most|all)` |

---

## 三、架构决策、路线图与历史档案（ADRs, Roadmap & Archive）

| 文档 | 状态 | 说明 |
| :--- | :--- | :--- |
| [05-decisions-and-open-questions.md](05-decisions-and-open-questions.md) | **已全部定型（ADR）** | 记录命名、纯 Taut 零 C 胶水宿主、双前端防腐、性能/速度甜点、逃生钩子、反偏见铁三角与 Ring-2 优先级等全部已拍板决策 |
| [roadmap.md](roadmap.md) | **已同步至 `v1.3.4`** | Phase 0 ~ Phase 11（`v1.3.4`）完整里程碑验收记录与后续展望 |
| [09-phase0.5-spike-report.md](09-phase0.5-spike-report.md) | **历史档案（Phase 0.5）** | 早期宿主就绪度 4/4 真机探针原始数据（留存备查） |
