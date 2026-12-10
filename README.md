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

## 当前实现状态（`kova 0.8.2` — Taut D-26 Go 风格纯目录包 + 严格 DAG + 多线程并行 `-j8` + 统一 `RV32/RV64GC` + `.kbc` 进程内 FFI）

> **全仓库已验证**：`11,447` 条编译期形式化证明全绿（`11,057 L0-fast + 390 L1-Z3`，`--receipt-out` SHA-256 收据零污点 `taint_reasons == []`），`42/42` AOT 零泄漏测试（全部 `live=0`），`58` 个源文件 / `27` 个 Go 风格纯目录包严格拓扑无环 DAG（`0` 自导入、`0` 环、`0` Ring-1 上行泄漏），独立原生 `kova` CLI（2.4 MB）与零符号泄漏 `libkova/libkova.taut` → `libkova.dylib`（10 个 `_kova_*` 导出、**0 个 `_taut_*` 符号泄漏**），且已通过 `.kbc` 二进制通道 + 进程内 `libkova.dylib` FFI 完成 **17,500 行 Kova 自身编译器的 Stage-1 8 线程并行（`-j8`）100% SHA-256 比特级自举不动点**。

| 能力模块 | 已落地实现 | 外部工具独立实测验证 |
| :--- | :--- | :--- |
| **Layer 0 `Kova-ABI`** | `@repr(C)` 结构体/联合体/位域布局（32/64-bit 参数化）、`c`/`sysv`/`win64`（32B shadow + `sret`）/`stdcall`（callee-pops）分类、Kova-ABI `sret` 降级 Pass（`abi/lower_call.taut`）、单一事实源 C11 `.h` 生成（`abi/c_abi.taut`） | Apple `clang -std=c11 -Wall -Werror -fsyntax-only` **0 警告通过** |
| **Layer 1 KIR 内核 & 黄金预言机** | 16B 紧凑 `InstData` Arena、`UnsealedBlockToken` 线性封口、完整原语（`f32`/`f64`、`v128`、`data.mut`/`bss`、`sym_addr`、`call_indirect`、`switch`、`atomic_*`）、`.kbc` 紧凑二进制编解码、SHA-256 ICF、共享 CHK 支配树模块（`ir/dom.taut`）、Verifier、参考解释器（`ir/*.taut`） | `1M` 指令构建 `29.4 ms` / 验证 `95.2 ms`；`100k` 层零栈增长 `tailcall`；`.kbc` 体积比 `.kir` 缩减 **-42%** |
| **Layer 1.5 Tier-2 优化 & 多线程并行** | 寄存器压力感知 `mem2reg` SSA 提升（`opt/mem2reg.taut`）+ 预算可控多块 CFG 拼接内联器（`opt/inline.taut`）+ 独立 LICM（`opt/licm.taut`）+ 单遍支配保护 `aegraph`（`opt/aegraph.taut`）+ `LinearTaskScope` 确定性多线程并行后端（`backend/codegen/par_cache.taut` / `-j1..8`） | 17.5k 行自举模块 `-O2` 体积由 `4.35 MB` 降至 **`1.90 MB`（-56.3%）**，`-O2 -j8` + `.kbc` 编译耗时由 `6.29 s` 降至 **`1.48 s`（提速 4.25×）**；Apple Silicon 浮点与内联基准超越 LLVM `-O2` |
| **Layer 2–4.5 AArch64 & x86_64 后端** | 目标中立 `backend/mir/` + `.ktpk` v2 丰富 `AbiSpec`（`backend/codegen/` 零硬编码架构）；**多寄存器类 `GPR`/`FPR` 分配**（直接原生 FP 寄存器码生成 + 真 C-ABI `d0..d7`/`xmm0..xmm7` 传参）、>32KB 零冲突栈帧、±16MB PIC 函数指针、`backend/codegen/post_ra_verify.taut` Kildall 符号后验校验；`backend/obj/` Mach-O / ELF64 DWARF v4（含 `DW_TAG_formal_parameter`）+ Win64 PE-COFF SEH `.xdata`/`.pdata` | `codesign --verify -v` 全绿；`xcrun llvm-dwarfdump --verify` **Mach-O + ELF64 AArch64 + ELF64 x86_64 全部 0 错误**；`xcrun llvm-objdump -h -r` Win64 SEH 校验全绿 |
| **Layer 2–4.5 RISC-V（32/64）& ESP32/Xtensa** | 独立可插拔 Target Pack 子包（`target/{riscv32,riscv64,xtensa}/`）+ **统一 XLEN 参数化 `backend/emit/rv/` 同时驱动 `RV32IMAF` 与 `RV64GC` LP64D 原生浮点/ELF64**、后向 `L32R` 字面量池、16-bit Density 压缩、`ENTRY/CALL8/RETW.N`、硬件原子指令、双位级 ISA 模拟器 + `backend/mir/hooks_wasm.taut` 勘误沙箱 | **真实 `qemu-system-riscv32`、`qemu-system-riscv64`（LP64D 原生双精度浮点 `KOVA_RV64_QEMU_PASS:97`）与 `qemu-system-xtensa` 三路裸机真跑全绿**；Xtensa 体积缩小 **2.2×–3.4×** |
| **Layer 4.5 `kova-link` & 零 `ld` 直出** | 统一 `backend/link/` 包（`exe_common`/`exe_macho`/`exe_elf`/`exe_pe`/`ext_link`/`exe_link`/`linker` 同包零冗余导入）；**真实外部 `.o`/`.a` 二进制段提取与双向重定位合并**（`kova exe --ext`）；SHA-256 ICF 与 Post-Link 校验 | 真实 `cc -O2` + `ar rcs` → `kova exe --ext`（3.4 ms，**0 次调用 `ld64`**）→ `codesign --verify -v` → Apple Silicon 原生执行通过 |
| **Ring 2 可选模块（Wasm / SIMT / GC / Coro）** | 统一 Ring-2 目录布局：`mod_wasm/wasm.taut`（Table/Elem、`.data`/`.bss`、SIMD128、尾调用）、`mod_simt/simt.taut`（WGSL/MSL/SPIR-V）、`mod_gc/stackmap.taut`（`KSM0` 安全点栈图）、`mod_coro/coro.taut`（无栈协程状态机降级） | `wasmtime` 实时运行与 Apple Silicon 100% 一致；无栈协程 `MAP_JIT` 差分全绿 |
| **6 引擎 `kova-tck`、`libkova` & Taut 自举** | 6 引擎差分 + Fuzzer（`tck/conformance.taut`）；Track-B 穷举 `QF_BV` 规则证明器（`verify/rule_prover.taut`）；`@ffi.export` 生产级 `libkova.dylib`（含 `kova_compile_file` / `kova_build_exe_from_file` 直读 `.kbc`）；**模块化 `tenon-lang/crates/taut-llvm/src/kova/`**（`types.rs`/`calls.rs`/`lower.rs`/`kbc.rs`/`ffi_bridge.rs`，进程内 `dlopen` 零子进程 + `TautObj` 兼容多线程闭包与 channel 桥） | 35 模块 / **105 组 6 引擎差分 0 偏差**；独立 C & Rust 宿主全绿；**17,500 行 Stage-0 `-j8` == Stage-1 `-j1` == Stage-1 `-j8`（8 线程并行自编）100% SHA-256 比特级一致** |

### 快速命令

```bash
export PATH="$HOME/.local/bin:$PATH"
taut check --tests --receipt-out /tmp/kova_receipt.json main.taut # 11,447 条形式化证明 + SHA-256 零污点收据
taut check libkova/libkova.taut                                   # 9,948 条形式化证明校验独立 C-ABI 共享库包
taut test --backend aot main_test.taut                            # 运行 42 项全量 AOT 零泄漏测试（全部 live=0）
taut build main.taut --opt O2 -o ~/.local/bin/kova                # 构建独立 kova CLI
taut build libkova/libkova.taut --lib shared --opt O2 --emit-header include/kova.h -o ~/.local/lib/libkova.dylib
kova pack-check && kova verify-rules && kova tck 30               # 6 套 Target Pack + Track-B 14 条规则证明 + 6 引擎差分
kova compile examples/sum_loop.kir aarch64 /tmp/s.o -O2 -j8       # 多线程并行编译（自动识别 .kbc / .kir）
kova compile examples/sum_loop.kir riscv64 /tmp/r.o -O2           # 统一 XLEN=64 RV64GC LP64D 原生 ELF64 发射
kova exe examples/sum_loop.kir aarch64 /tmp/s -O2 --entry sum_to  # 零 cc/ld/codesign 直出 Apple Silicon 原生可执行文件（支持 --ext foo.a）
bash examples/ffi_host/test_libkova.sh                            # 构建 libkova.dylib/.a 并运行 C & Rust 宿主集成测试
bash scripts/run_qemu_tests.sh                                    # 全量 6/6 真机仿真验收（Apple Silicon + QEMU RV32/RV64/Xtensa + Wasm + DWARF）
bash scripts/bench_vs_llvm.sh                                     # Apple Silicon ARM64 Kova vs LLVM -O2 实测对比基准
taut build main.taut --backend kova --opt O2 -o /tmp/kova_stage1  # 经 .kbc + 进程内 libkova.dylib 自举编译 17,500 行 Kova 编译器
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
