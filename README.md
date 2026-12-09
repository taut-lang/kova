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

## 当前实现状态（`kova 0.7.0` — 纯 Taut `0.5.0+` 全链路 4-ISA + Wasm + 3-OS 零 `cc` 直出 + DWARF v4 + 硬件仿真）

> **全仓库已验证**：`7,936` 条编译期形式化证明全绿（含 AArch64/x86_64/RV32IM/Xtensa 全多段位域 `ensures` 100% L0Fast 可逆性证明与 PR #191 `unquote_ident` 编译期 ISA 生成器），`36/36` AOT 零泄漏测试（全部 `live=0`），独立原生 `kova` CLI（2.2 MB）与零符号泄漏 `libkova.dylib`（1.4 MB，8 个 `_kova_*` 导出、**0 个 `_taut_*` 符号泄漏**）。

| 能力模块 | 已落地实现 | 外部工具独立实测验证 |
| :--- | :--- | :--- |
| **Layer 0 `Kova-ABI`** | `@repr(C)` 结构体/联合体/位域布局（32/64-bit 参数化）、`c`/`sysv`/`win64`（32B shadow + `sret`）/`stdcall`（callee-pops）分类、单一事实源 C11 `.h` 生成（`abi/c_abi.taut`） | Apple `clang -std=c11 -Wall -Werror -fsyntax-only` **0 警告通过** |
| **Layer 1 KIR 内核 & 黄金预言机** | 16B 紧凑 `InstData` Arena、`UnsealedBlockToken` 线性封口、完整原语（`f32`/`f64`、`v128`、`data.mut`/`bss`、`sym_addr`、`call_indirect`、`switch`、`atomic_*`）、`.kbc` 编解码、SHA-256 ICF、CHK 支配树 Verifier、参考解释器（`ir/*.taut`） | `1M` 指令构建/验证毫秒级；`100k` 层零栈增长 `tailcall` |
| **Layer 1.5 Tier-2 优化管线** | `mem2reg` SSA 提升 + 单遍纯函数内联器（`opt/inline.taut`）+ 单遍支配保护 `aegraph` GVN/常量折叠/代数化简/强度削减/LICM/DCE（`opt/aegraph.taut`） | 全链路 Post-Pass Verifier 强制门禁；105 组差分回归 100% 等价 |
| **Layer 2–4.5 AArch64 & x86_64 后端** | `aarch64-macos`（Mach-O + **零 `cc` SHA-256 签名直出**）、`aarch64-linux`/`x86_64-linux`（ELF64）、`x86_64-win64`（PE-COFF `.obj` + **PE32+ `.exe` 真实 `kernel32.dll` IAT**）；调用边界分池 + 循环权重驱逐 + 原地拷贝合并 RA + Kildall 符号后验校验；O(1) PC 相对跳转表与硬件原子指令 | `codesign --verify -v` 校验通过并原生运行；`xcrun llvm-dwarfdump --verify` **0 错误**（`.debug_abbrev`/`.debug_info`/`.debug_line`/`.eh_frame`）；`llvm-objdump -d` 验证全绿 |
| **Layer 2–4.5 RISC-V 32IMAF & ESP32/Xtensa** | 可组合 Overlay 引擎（`riscv32i+m+a+f`、`xtensa-core+windowed+density+fp`）、后向 `L32R` 字面量池、16-bit Density 压缩、`ENTRY/CALL8/RETW.N`、`AMOADD.W`/`LR.W`/`SC.W`/`S32C1I`、ELF32 `.o` + 双位级 ISA 模拟器 + `hooks.wasm` 勘误沙箱 | **真实 `qemu-system-riscv32 -machine virt` 与 `qemu-system-xtensa -machine sim` 裸机直接执行通过**；Xtensa 代码体积较 RV32/A64 缩小 **2.2×–3.4×** |
| **Layer 4.5 `kova-link` 链接器** | 内存直通多模块符号合并、SHA-256 ICF 折叠、Unix `ar` 静态归档解析器（GNU & BSD `#1/N`）、Mach-O 64 / ELF64 符号检视（`kova inspect`）与 Post-Link 闭包校验（`backend/linker.taut`） | `ar rcs` + `kova inspect` + Apple `ld64` 实测全绿 |
| **Ring 2 可选模块（Wasm / SIMT / GC）** | `kova-mod-wasm`（Table/Elem `call_indirect`、`switch`、`.data`/`.bss`、SIMD128、多值返回、O(1) 尾调用）、`kova-mod-simt`（WGSL/MSL/SPIR-V）、`kova-mod-gc`（`KSM0` 安全点栈图） | `wasmtime` + `Node.js v24` 双引擎实时运行与 Apple Silicon 100% 一致 |
| **6 引擎 `kova-tck` & 生产级 `libkova`** | 6 引擎差分一致性 + Fuzzer（`tck/conformance.taut`）；Track-B 穷举 `QF_BV` 规则证明器（`verify/rule_prover.taut`）；`@ffi.export` 生产级 `libkova.dylib`/`libkova.a`（ABI v0.7.0 = 700）与 `tenon-lang --backend kova` 深度集成 | 35 模块 / **105 组 6 引擎差分 0 偏差**；独立 C（`include/kova.h`）与 Rust 宿主实跑 JIT/编译/可执行直出全绿 |

### 快速命令

```bash
export PATH="$HOME/.local/bin:$PATH"
taut test --backend aot main_test.taut                     # 运行 36 项全量 AOT 零泄漏测试（7,936 证明）
taut build main.taut --opt O2 -o ~/.local/bin/kova         # 构建独立 kova CLI
kova pack-check && kova verify-rules && kova tck 30        # Target Pack + Track-B 14 条规则证明 + 6 引擎差分
kova compile examples/sum_loop.kir aarch64 /tmp/s.o --debug # 发射 Mach-O arm64 + DWARF v4 (.debug_info/.eh_frame)
kova exe examples/sum_loop.kir aarch64 /tmp/s -O2 --entry sum_to # 零 cc/ld/codesign 直出 Apple Silicon 原生可执行文件
kova inspect /tmp/libfoo.a                                 # 解析 Unix ar 静态库与 Mach-O/ELF64 符号表
bash examples/ffi_host/test_libkova.sh                     # 构建 libkova.dylib/.a 并运行 C & Rust 宿主集成测试
bash scripts/run_qemu_tests.sh                             # 全量真机仿真验收（Apple Silicon + QEMU RV32/Xtensa + Wasm + DWARF）
```

---

## 设计文档导航

所有架构规范与演进记录按顺序组织如下：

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
14. [roadmap.md](docs/roadmap.md) — **演进路线图**：Phase 0 ~ Phase 5 核心能力（4 原生 ISA `AArch64`/`x86_64`/`RV32IM`/`ESP32-Xtensa` + Ring 2 Wasm + 3 OS 目标格式 Mach-O/ELF/PE-COFF + `kova-link` ICF + 6 引擎 `kova-tck`）均已落地并通过外部工具链实测。
