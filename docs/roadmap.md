# Kova 演进路线图（Phased Roadmap）

本路线图采用**“尽早端到端闭环 + 尽早引入异构架构压测”**的工程策略，避免陷入写两年 IR 却吐不出一行机器码的学术陷阱。

---

## Phase 0：架构规范与关键决策收敛（已完成 ✅）
- [x] 确认项目命名：**Kova**
- [x] 完成核心问题剖析、总体分层架构、近五年新语言全景调研、Taut 双向赋能评估与零配置跨平台链接体系（Docs `00` ~ `08`）
- [x] 拍板 [05-decisions-and-open-questions.md](05-decisions-and-open-questions.md) 关键架构决策（纯 Taut 宿主、单管线分级编译、三圈层防腐边界、`stdcall`/`win64`/`sysv` 兼容与逐层形式化验证）
- [x] 冻结 [docs/spec/kir-v0.1.md](spec/kir-v0.1.md) 与 [docs/spec/target-contract-v0.1.md](spec/target-contract-v0.1.md) 正式规范

---

## Phase 0.5：Taut 宿主就绪度探针（Host Readiness Spike — 已完成 ✅）
**结论**：4/4 探针真机全绿通过，详见 [09-phase0.5-spike-report.md](09-phase0.5-spike-report.md)（复现：`bash spikes/host-readiness/run_all.sh`）。
- [x] 100 万条 16B Pure SoA Arena 压测（构建 4.8ms / 验证 0.84ms，零单指令堆分配 `allocs=4, live=0`，L0 100% 边界检查擦除，`UnsealedBlock -> SealedBlock` 线性门禁通过）
- [x] `std.sync` 多线程并发读取共享只读上下文 + 独立 FunctionArena 并行压测（8M 指令 8 核 4.94ms / **7.81× 线性加速**，哈希比特一致，`live=0`）
- [x] `@ffi.export` 导出 44 KB `libkova_probe.a` + `kova_probe.h` + `kova_probe.rs`，分别在独立 C 与 Rust 宿主中链接执行 10,000 次 FFI 调用零冲突
- [x] macOS Apple Silicon `MAP_JIT` 65 行 C shim 探针（纯 Taut 精化类型校验 AArch64 编码器 24.4 µs 发射并原生执行 `add` 与 1M 次 `sum` 循环）

---

## Phase 1：KIR 核心内核与黄金语义预言机（已完成 ✅）
**实测交付**：完整纯 Taut `0.4.0` 实现（`779` 条编译期形式化证明通过，`170` 处边界检查 L0 消除，`588` 处无溢出消除，`7/7` AOT 零泄漏测试 `live=0`，独立 `kova` 原生二进制 **512 KB**）：
- [x] 冻结规范 [docs/spec/kir-v0.1.md](spec/kir-v0.1.md)（含 `fast`/`c`/`tailcc`/`interrupt`/`stdcall`/`win64`/`sysv` 调用约定）与 [10-per-layer-formal-verification.md](10-per-layer-formal-verification.md)
- [x] 16B 紧凑 `InstData` 平坦 Arena + `UnsealedBlockToken -> SealedBlockToken` 线性封口门禁（`ir/types.taut`, `ir/module.taut`）
- [x] `.kir` 文本解析器/打印器与 `.kbc` 紧凑二进制编解码器 + SHA-256 结构内容哈希 ICF（`ir/parser.taut`, `ir/printer.taut`, `ir/binary.taut`）
- [x] 线性时间形式化 KIR Verifier（Cooper-Harvey-Kennedy 支配树、严格 SSA、块参数、多值签名、`ptr<flash>` 只读与 `ptr<iram>` 4B 对齐检查，`ir/verify.taut`）
- [x] **KIR 参考解释器（黄金语义预言机）**：精确位宽 `wrap`/`nsw`/`nuw`/`ovf` 溢出、`poison`/`freeze`、多地址空间虚拟栈内存、多值返回与 **10 万层零栈增长 `tailcall` 蹦床**（`ir/interp.taut`）
- [x] 独立 `kova` CLI 与百万指令压测：`1,000,000` 条 16B KIR 指令构建 **27.7 ms**，完整 SSA+支配树+类型验证 **41.9 ms**

---

## Phase 2：单管线后端骨架 + `AArch64` 原生跑通（已完成 ✅）
**实测交付**：零 LLVM、零外部汇编器，纯 Taut `0.4.0` 单管线直接产出原生 Apple Silicon AArch64 机器码与零警告 Mach-O `.o`（`1,552` 条编译期形式化证明通过，`15/15` AOT 零泄漏测试 `live=0`，独立 `kova` 二进制 **660 KB**）：
- [x] 冻结 [docs/spec/target-contract-v0.1.md](spec/target-contract-v0.1.md)，实现版本化 `.ktpk` v1 目标包编解码与位域无重叠自检（`target/pack.taut`, `target/aarch64.taut`）
- [x] Layer 2 能力驱动 Core Legalizer（共享同一 16B KIR Arena，依据 `has_rem=0` 自动将 `srem`/`urem` 降级为 `div+mul+sub` 并经 Post-Legalize 门禁校验，`backend/legalize.taut`）
- [x] Layer 3A 统一 MIR 与声明式 KISLE 选指引擎（块参数周期安全并行拷贝 + 条件分支边蹦床，`backend/mir.taut`, `backend/isel.taut`）
- [x] Layer 3B Tier-0 循环感知线性扫描寄存器分配器 + **独立 Post-RA 形式化校验器**（拦截未保存 callee-saved、非法 `x18`、未初始化 scratch 读，`backend/regalloc.taut`）
- [x] Layer 4 L0 位域验证 AArch64 二进制发射器（含硬件溢出标志 `adds+b.vc+brk`、`smulh` 乘溢出校验、零栈增长尾调用、Post-Emit 分支偏移校验，`backend/emit_a64.taut`）
- [x] Layer 4.5 零 LLVM 原生 **ARM64 Mach-O `.o` 写入器**（含 `LC_BUILD_VERSION`，Apple `ld64` 零警告链接 C 宿主实跑 100 万层原生尾调用 + 多值返回，`backend/macho.taut`）与 `MAP_JIT` 实时差分校验（`kova verify-jit`：`KIR Oracle == Native AArch64`）

---

## Phase 3：异构硬件极限检验 — `ESP32 / Xtensa` 与 `RISC-V Overlay`（已完成 ✅）
**实测交付**：零修改核心前端/Legalizer/ISel/RA，用可组合 `.ktpk` Overlay 引擎落地 `riscv32i+m` 与 `xtensa-core+windowed+density` 两大嵌入式后端、ELF32/ELF64 目标文件生成器及双位级 ISA 模拟器：
- [x] 可组合 Target Overlay 引擎与 Fail-Closed 校验（`target/overlay.taut`）
- [x] `riscv32i` 基础包 + `+m` 扩展 Overlay + L0 位域无重叠验证编码器 + RV32IM 发射器（`target/riscv32.taut`, `backend/emit_rv32.taut`），`llvm-objdump -d` 逐指令反汇编全绿
- [x] `xtensa-core` + `+windowed`（`ENTRY`/`CALL8`/`RETW.N` + O(1) 窗口深度尾调用）+ `+density`（16-bit 压缩指令）+ 后向 `L32R` 字面量池 Pass（`target/xtensa.taut`, `backend/emit_xtensa.taut`）；同一模块 `.text` 较 RV32IM/AArch64 缩小 **2.2×–3.4×**
- [x] 规范兼容 ELF32（`EM_RISCV=243`、`EM_XTENSA=94`）与 ELF64（`EM_AARCH64=183`、`EM_X86_64=62`）`.o` 写入器（`backend/elf.taut`），通过系统 `file` 与 `llvm-objdump` 验证
- [x] 双位级功能 ISA 模拟器（`tck/sim_rv32.taut`、`tck/sim_xtensa.taut` 含 64 物理寄存器旋转窗口溢出栈与 `L32R` 实时解码）
- [ ] 后续演进：接入真机 ESP32 开发板烧录脚本与可选 `hooks.wasm` 硅片勘误沙箱

---

## Phase 4：Tier-2 优化、`Kova-ABI`、Ring 2 Wasm 与 5 引擎形式化验证闭环（核心闭环已完成 ✅）
**实测交付**：全仓库 `4,054` 条编译期形式化证明、`21/21` AOT 零泄漏测试（`live=0`）、独立 `kova` CLI（**975 KB**）与零符号泄漏 `libkova.dylib`（**411 KB**）：
- [x] Tier-2 单遍 Acyclic E-Graph 优化器（`opt/aegraph.taut`）：支配保护 GVN、常量折叠（严格保留 `.ovf` 陷阱）、代数化简、`-O2` 延迟 vs `-Oz` 代码体积强度削减、DCE 与 Post-Opt Verifier 强制门禁
- [x] Layer 0 `Kova-ABI` 布局与调用约定引擎（`abi/c_abi.taut`）：32/64-bit `@repr(C)` 结构体/联合体/位域布局、`win64`（32B shadow + `sret`）/`stdcall`（callee-pops）/`sysv`/`c` 分类，以及通过 `clang -std=c11 -Wall -Werror` 零警告校验的单一事实源 `.h` 生成器
- [x] Ring 2 `kova-mod-wasm` 直接 WebAssembly v1 二进制发射器（`backend/emit_wasm.taut`）：`loop + br_table` 任意 CFG 降级、原生多值返回、O(1) 栈自尾调用与线性内存，**`wasmtime` 与 `Node.js v24` 双运行时实跑 5/5 示例全绿**
- [x] **`kova-tck` 5 引擎跨架构一致性测试与确定性结构化 Fuzzer**（`tck/conformance.taut`）：35 模块 / 105 组差分实跑在 **47.6 ms** 内实现 `KIR Oracle == Opt-Oracle == Native AArch64 == RV32IM == Xtensa ESP32-S3` 零偏差
- [x] `@ffi.export` 可嵌入 `libkova.dylib`（411 KB，0 个 `_taut_*` 符号泄漏）与 `libkova.a`（461 KB，`--no-runtime`）C 宿主实跑通过（`libkova.taut`）
- [ ] 后续演进：完整 `SsaRA` 活跃区间拆分/合并、函数级并行调度与 `kova-link` 内存直通增量链接器

---

## Phase 5：4-ISA × 3-OS 全矩阵、`kova-link` ICF、拷贝合并与生态桥接（核心矩阵已完成 ✅）
**实测交付（`kova 0.6.0` @ Taut PR #178 `b637725`）**：`4,684` 条编译期形式化证明（全架构多段编码器 100% L0Fast 位域可逆）、`24/24` AOT 零泄漏测试（全部 `live=0`）、`1.09 MB` 独立 CLI 与 `454 KB` 零泄漏 `libkova.dylib`：
- [x] `x86_64`（SysV AMD64 & Win64 32B Shadow Space）完整 Target Pack、100% L0Fast 可逆 REX/ModRM/SIB 编码器、变长二进制发射器、位级 x86_64 模拟器与 **Windows PE-COFF `.obj`** 写入器（`target/x86_64.taut`, `backend/emit_x64.taut`, `backend/coff.taut`, `tck/sim_x64.taut`），`file` + `llvm-objdump -d` 验证全绿
- [x] 寄存器分配器原地拷贝合并（In-Place Copy-Coalescing，`backend/regalloc.taut`）：`sum_to` 代码体积缩减 **-22%**（`164B -> 128B`）、栈帧减半（`64B -> 32B`）
- [x] `kova-link` 内存直通多模块链接器 + **结构化 SHA-256 ICF 相同代码折叠** + Post-Link 形式化校验器（`backend/linker.taut`），Apple `ld64` 链接实跑通过
- [x] **`kova-tck` 升级至 6 引擎跨架构差分一致性**（`Oracle == Opt-Oracle == Native AArch64 == x86_64 == RV32IM == Xtensa ESP32-S3`，35 模块 / 105 组差分 47.2 ms 零偏差）
- [x] 移除全部 Taut 早期 workaround：AArch64/RV32IM/Xtensa/x86_64 多段编码器全量切换 100% L0Fast `ensures` 位域可逆证明，Spike 1 & `UnsealedBlockToken` 启用嵌套循环 `linear record` + `inout self`（`live=0`）
- [ ] 后续生态扩展：与 `taut-lang/taut` 对接 `--backend kova`（`.tmir -> .kir` 桥接）、Ring 2 `kova-mod-gc` / `kova-mod-simt`、以及独立可执行文件直出（Mach-O ad-hoc 签名 / ELF / PE `.exe`）
