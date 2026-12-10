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

## 当前实现状态（`kova 0.11.0` — 集中可调策略 `OptTuning` + 硬件预算感知 + Go 风格 `.kpgo` PGO + `-g` 精确 Trap + 自动调参器）

> **全仓库已验证**：`12,959` 条编译期形式化证明全绿（`12,542 L0-fast + 417 L1-Z3`，`--receipt-out` SHA-256 收据零污点 `taint_reasons == []`），`52/52` AOT 零泄漏测试（全部 `live=0`），`72` 个源文件 / `31` 个 Go 风格纯目录包严格拓扑无环 DAG（`0` 自导入、`0` 环、`0` `opt → target` 泄漏、`0` Ring-1 上行泄漏），独立原生 `kova` CLI（`2.79 MB`）与零符号泄漏 `libkova/libkova.taut` → `libkova.dylib`（`1.74 MB`，10 个 `_kova_*` 导出、**0 个 `_taut_*` 符号泄漏**，配套 C / Python3 / Rust `kova-sys` 三语言绑定），且已通过 `.kbc` 二进制通道 + 进程内 `libkova.dylib` FFI 完成 **Kova 自身编译器（985 函数 / 8.38 MB KIR）的 Stage-1 8 线程并行（`-j8`）100% SHA-256 比特级自举不动点（`1.49 MB` 原生二进制）**。

### Apple Silicon ARM64 实测基准对比（`scripts/bench_vs_llvm.sh`, `-O2` 稳态）

| 基准负载 | Kova `v0.9.0` | Kova `v0.10.0` | **Kova `v0.11.0`** | LLVM `-O2` | 相对提升 / 对比 | 产物体积（Kova / LLVM） |
| :--- | :---: | :---: | :---: | :---: | :--- | :---: |
| **`bench_int`**（20M 溢出校验循环） | `21.3 ms` | `17.6 ms` | **`13.7 ms`** | `13.7 ms` | **提速 1.55×，100% 追平 LLVM `-O2`**（编译 `9.4 ms`） | `16 KB` / `33 KB`（**-51%**） |
| **`bench_fp`**（10M 浮点循环） | `30.8 ms` | `8.2 ms` | **`8.3 ms`** | `8.2 ms` | **提速 3.71×，贴近串行 `fadd` 物理极限**（编译 `8.5 ms`） | `16 KB` / `33 KB`（**-50%**） |
| **`bench_inline`**（10M 多块内联循环） | `21.0 ms` | `13.0 ms` | **`7.7 ms`** | `15.0 ms` | **提速 2.73×，反超 LLVM `-O2` 1.95×**（编译 `8.2 ms`） | `16 KB` / `33 KB`（**-51%**） |

| 能力模块 | 已落地实现 | 外部工具独立实测验证 |
| :--- | :--- | :--- |
| **Layer 0 `Kova-ABI`** | `@repr(C)` 结构体/联合体/位域布局（32/64-bit 参数化）、`c`/`sysv`/`win64`（32B shadow + `sret`）/`stdcall`（callee-pops）分类、Kova-ABI `sret` 降级 Pass（`abi/lower_call.taut`）、单一事实源 C11 `.h` 生成（`abi/c_abi.taut`） | Apple `clang -std=c11 -Wall -Werror -fsyntax-only` **0 警告通过** |
| **Layer 1 KIR 内核 & 黄金预言机** | 16B 紧凑 `InstData` Arena、`UnsealedBlockToken` 线性封口、D-27 `@derive(FromRepr, Name) @ffi.repr(UInt8) enum KirOp` + `comptime for` `match`（`is_licm_hoistable_op`）、完整原语（`f32`/`f64`、`v128`、`data.mut`/`bss`、`sym_addr`、`call_indirect`、`switch`、`atomic_*`）、`.kbc` 紧凑二进制、SHA-256 ICF、共享 CHK 支配树（`ir/dom.taut`）、Verifier、参考解释器 | `1M` 指令构建 `15.4 ms` / 验证 `39.2 ms`；`100k` 层零栈增长 `tailcall`；`.kbc` 体积比 `.kir` 缩减 **-42%** |
| **Layer 1.5 4 阶段单调管线、`OptTuning` 与 `.kpgo` PGO** | **声明式 Pass Manager**（`opt/pipeline.taut`）+ **集中策略配置**（`opt/tuning.taut` + `--tune k=v,...`，支持 `apply_hw_budget` 按目标安全 GPR 池/顺序核自动收敛，零 `opt → target` 依赖）+ **Go 风格离线采样 `.kpgo`**（`opt/pgo.taut` + `--pgo`，精确作用于热点边内联、偏置分支跳过 If-Conv、热函数 LSR 预算）+ 零依赖多轮自动调参器（`scripts/autotune.py`） | 985 函数自举不动点 SHA-256 比特一致（`1.49 MB`）；`bench_int` `13.7 ms`（==LLVM）、`bench_fp` `8.3 ms`（≈LLVM `8.2 ms`）、`bench_inline` **`7.7 ms`（快于 LLVM `15.0 ms` 1.95×）**；实测冷区 Trap 外置提速 **+38%** |
| **Layer 2–4.5 `.ktpk` v3、模式选指、精确 RA 与 `-g` 精确 Trap** | 全 5 ISA 统一 D-27 `pack_bits` + `comptime` 表生成器（100% L0Fast）；多节点模式选指与零跳板旋转循环回边选指；62-bit 位图精确 CFG 活跃性 + 回边拷贝合并 RA；**Pre-RA 列表调度器按 `FEAT_IN_ORDER` 自动门控**（RV32/RV64/Xtensa 自动开启，乱序核默认跳过免增压）；**函数尾共享冷区 Trap 桩按 `-g` 自动关闭**（调试期保留逐条精确崩溃 PC） | 全 52 项 AOT 零泄漏测试与 6 引擎 TCK 全绿；DWARF v4 `.o` 体积再降 **-37%**、Wasm 再降 **-44%**；`codesign --verify -v` & `llvm-dwarfdump --verify` **0 错误** |
| **Layer 2–4.5 完整 `RV64GC` / `RV32` & ESP32/Xtensa** | 统一 XLEN 参数化 `backend/emit/rv/` + **真实 16-bit RV64C 压缩指令（`pack_bits[UInt16]`：`C.MV`/`C.LI`/`C.ADD`/`C.ADDI`/`C.LDSP`/`C.SDSP`/`C.JR`）**、`+zbb`（`CLZ`/`CTZ`/`CPOP`/`REV8`）、**RV64 独立 `ELF64 ET_EXEC`**（`e_flags=0x5`）；Xtensa ESP32-S3（`L32R`、16-bit Density、`ENTRY/CALL8/RETW.N`、`LOOP`/`LOOPNEZ` 硬件循环、`FDIV`、`+esp-pie` 128-bit AI SIMD） | **真实 `qemu-system-riscv32`、`qemu-system-riscv64`（实跑 16-bit RVC 压缩 + LP64D 双精度浮点 `KOVA_RV64_QEMU_PASS:97`，`.text=170B`）与 `qemu-system-xtensa` 三路裸机真跑全绿**；`llvm-objdump --mattr=+c` 逐指令确认 |
| **Layer 4.5 `kova-link`、`.kplat` 与 `kova-builtins`** | 统一 `backend/link/` 包：**声明式 `.kplat` 平台符号桩注册表**（6 套平台：`macos-arm64`/`linux-{x86_64,aarch64,riscv64}`/`windows-x64`/`freestanding-rv32i`）+ **按需纯 KIR `kova-builtins` 生成器**（`__kova_{mul,udiv,sdiv}_i32`，零 `libgcc`/`compiler-rt`，支持裸机 `rv32i`）+ 真实外部 `.o`/`.a` 二进制段提取与双向重定位合并（`kova exe --ext`） | `kova builtins` 在解释器、裸机 `rv32i` 与 Apple Silicon `MAP_JIT` 三端实跑全绿；`cc -O2` + `ar rcs` → `kova exe --ext` 零 `ld64` 签名执行通过 |
| **Ring 2 可选模块（Wasm / SIMT / GC / Coro）** | 统一 Ring-2 目录布局：`mod_wasm/wasm.taut`（Table/Elem、`.data`/`.bss`、SIMD128、尾调用）、`mod_simt/simt.taut`（WGSL / 多块 CFG Apple Metal MSL / SPIR-V）、`mod_gc/stackmap.taut`（`KSM0` 安全点栈图）、`mod_coro/coro.taut`（多阶段无栈协程状态机降级） | **Apple `xcrun metal -c` 零错误编译 Kova 生成的 `.metal` 为 `3,552B` `.air` GPU 着色器**；C 宿主解析验证 `KSM0` 栈图；3 阶段无栈协程原生 Apple Silicon `MAP_JIT` 实跑通过；`wasmtime` 与原生 100% 一致 |
| **6 引擎 `kova-tck`、`libkova` 多语言绑定 & Taut 自举** | 6 引擎差分 + Fuzzer（`tck/conformance.taut`）；Track-B 穷举 `QF_BV` 规则证明器（`verify/rule_prover.taut`）；`@ffi.export` 生产级 `libkova.dylib` + **`bindings/kova.pc.in`、`bindings/python/kova.py`、`bindings/rust/kova-sys/`**；模块化 `tenon-lang/crates/taut-llvm/src/kova/` 进程内 FFI | 35 模块 / **105 组 6 引擎差分 0 偏差**；C / Python3 / Rust 三宿主实跑全绿；**904 函数 Stage-0 `-j8` == Stage-1 `-j1` == Stage-1 `-j8` 100% SHA-256 比特级一致** |

### 快速命令

```bash
export PATH="$HOME/.local/bin:$PATH"
taut check --tests --receipt-out /tmp/kova_receipt.json main.taut # 12,959 条形式化证明 + SHA-256 零污点收据
taut check libkova/libkova.taut                                   # 11,183 条形式化证明校验独立 C-ABI 共享库包
taut test --backend aot main_test.taut                            # 运行 52 项全量 AOT 零泄漏测试（全部 live=0）
taut build main.taut --opt O2 -o ~/.local/bin/kova                # 构建独立 kova CLI
taut build libkova/libkova.taut --lib shared --opt O2 --emit-header include/kova.h -o ~/.local/lib/libkova.dylib
kova pack-check && kova verify-rules && kova tck 30               # 6 套 Target Pack + Track-B 14 条规则证明 + 6 引擎差分
kova pack-export aarch64+lse /tmp/a64_lse.ktpk                    # 导出版本化 .ktpk v3 架构包（支持 13 种内置与 Overlay 配置）
kova compile examples/sum_loop.kir aarch64 /tmp/s.o --target-pack /tmp/a64_lse.ktpk # 运行时动态加载外部 .ktpk（零重编译 kova）
kova opt examples/sum_loop.kir --target x86_64-linux --print-tuning # 查看硬件自适应 OptTuning 预算（支持 --tune 与 --pgo）
kova kplat-info linux-riscv64 && kova builtins /tmp/builtins.kbc  # 查看 .kplat 平台符号桩并生成纯 KIR kova-builtins.kbc
kova exe examples/sum_loop.kir riscv64 /tmp/s_rv64 --entry sum_to # 零 cc/ld 直出 RV64GC (16-bit RVC) 独立 ELF64 ET_EXEC
kova exe examples/sum_loop.kir aarch64 /tmp/s -O2 --entry sum_to  # 零 cc/ld/codesign 直出 Apple Silicon 原生可执行文件（支持 --ext/--tune/--pgo/-g）
python3 scripts/autotune.py                                       # 零依赖多轮自动调参器（Fail-Closed 输出一致性校验）
bash examples/ffi_host/test_libkova.sh && python3 bindings/python/kova.py # C / Rust / Python3 三语言 libkova 实测
bash scripts/run_qemu_tests.sh                                    # 全量 6/6 真机仿真验收（Apple Silicon + QEMU RV32/RV64C/Xtensa + Wasm + DWARF）
bash scripts/bench_vs_llvm.sh                                     # Apple Silicon ARM64 Kova vs LLVM -O2 稳态实测对比基准
taut build main.taut --backend kova --opt O2 -o /tmp/kova_stage1  # 经 .kbc + 进程内 libkova.dylib 自举编译 Kova 编译器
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
