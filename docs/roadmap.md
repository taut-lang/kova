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
- [x] 真机 ESP32-S3/ESP32-C3 烧录与 ELF32 校验脚本（`scripts/esp32_flash.sh`）、ELF32 `.rela.text` 重定位（`R_RISCV_CALL_PLT`/`R_RISCV_JAL`/`R_XTENSA_SLOT0_OP`）与有界 Gas `hooks.wasm` 硅片勘误沙箱（`target/hooks_wasm.taut`）

---

## Phase 4：Tier-2 优化、`Kova-ABI`、Ring 2 Wasm 与 5 引擎形式化验证闭环（核心闭环已完成 ✅）
**实测交付**：全仓库 `4,054` 条编译期形式化证明、`21/21` AOT 零泄漏测试（`live=0`）、独立 `kova` CLI（**975 KB**）与零符号泄漏 `libkova.dylib`（**411 KB**）：
- [x] Tier-2 单遍 Acyclic E-Graph 优化器（`opt/aegraph.taut`）：支配保护 GVN、常量折叠（严格保留 `.ovf` 陷阱）、代数化简、`-O2` 延迟 vs `-Oz` 代码体积强度削减、DCE 与 Post-Opt Verifier 强制门禁
- [x] Layer 0 `Kova-ABI` 布局与调用约定引擎（`abi/c_abi.taut`）：32/64-bit `@repr(C)` 结构体/联合体/位域布局、`win64`（32B shadow + `sret`）/`stdcall`（callee-pops）/`sysv`/`c` 分类，以及通过 `clang -std=c11 -Wall -Werror` 零警告校验的单一事实源 `.h` 生成器
- [x] Ring 2 `kova-mod-wasm` 直接 WebAssembly v1 二进制发射器（`backend/emit_wasm.taut`）：`loop + br_table` 任意 CFG 降级、原生多值返回、O(1) 栈自尾调用与线性内存，**`wasmtime` 与 `Node.js v24` 双运行时实跑 5/5 示例全绿**
- [x] **`kova-tck` 5 引擎跨架构一致性测试与确定性结构化 Fuzzer**（`tck/conformance.taut`）：35 模块 / 105 组差分实跑在 **47.6 ms** 内实现 `KIR Oracle == Opt-Oracle == Native AArch64 == RV32IM == Xtensa ESP32-S3` 零偏差
- [x] `@ffi.export` 可嵌入 `libkova.dylib`（411 KB，0 个 `_taut_*` 符号泄漏）与 `libkova.a`（461 KB，`--no-runtime`）C 宿主实跑通过（`libkova.taut`）
- [x] 完整 SSA 提升与寄存器优化闭环：`mem2reg`（支配边界 + 块参数提升，`opt/mem2reg.taut`）、LICM 常量外提 + 常量分支折叠、`SsaRA` 常量驱逐重物质化 + 独立 Kildall 符号 Post-RA 校验器（`backend/regalloc.taut`）、多线程确定性并行编译 + SHA-256 函数级增量缓存（`backend/par_cache.taut`）

---

## Phase 5：4-ISA × 3-OS 全矩阵、`kova-link` ICF、拷贝合并与生态桥接（核心矩阵已完成 ✅）
**实测交付（`kova 0.6.0` @ Taut PR #178 `b637725`）**：`4,684` 条编译期形式化证明（全架构多段编码器 100% L0Fast 位域可逆）、`24/24` AOT 零泄漏测试（全部 `live=0`）、`1.09 MB` 独立 CLI 与 `454 KB` 零泄漏 `libkova.dylib`：
- [x] `x86_64`（SysV AMD64 & Win64 32B Shadow Space）完整 Target Pack、100% L0Fast 可逆 REX/ModRM/SIB 编码器、变长二进制发射器、位级 x86_64 模拟器与 **Windows PE-COFF `.obj`** 写入器（`target/x86_64.taut`, `backend/emit_x64.taut`, `backend/coff.taut`, `tck/sim_x64.taut`），`file` + `llvm-objdump -d` 验证全绿
- [x] 寄存器分配器原地拷贝合并（In-Place Copy-Coalescing，`backend/regalloc.taut`）：`sum_to` 代码体积缩减 **-22%**（`164B -> 128B`）、栈帧减半（`64B -> 32B`）
- [x] `kova-link` 内存直通多模块链接器 + **结构化 SHA-256 ICF 相同代码折叠** + Post-Link 形式化校验器（`backend/linker.taut`），Apple `ld64` 链接实跑通过
- [x] **`kova-tck` 升级至 6 引擎跨架构差分一致性**（`Oracle == Opt-Oracle == Native AArch64 == x86_64 == RV32IM == Xtensa ESP32-S3`，35 模块 / 105 组差分 47.2 ms 零偏差）
- [x] 移除全部 Taut 早期 workaround：AArch64/RV32IM/Xtensa/x86_64 多段编码器全量切换 100% L0Fast `ensures` 位域可逆证明，Spike 1 & `UnsealedBlockToken` 启用嵌套循环 `linear record` + `inout self`（`live=0`）
- [x] 生态桥接与全路线图闭环（Waves 1–7，**`6,625` 条编译期形式化证明，`32/32` AOT 零泄漏测试 `live=0`**）：
  - **零 `cc`/零 `ld`/零 `codesign` 独立原生可执行文件直出**（`backend/exe_link.taut` + `kova exe`）：支持 macOS arm64 `MH_EXECUTE`（纯 Taut `linear record UnsignedMachoExe` 门禁 + 4 KiB 页 SHA-256 ad-hoc 签名，通过系统 `codesign --verify -v`）、Linux AArch64/x86_64 `ELF64 ET_EXEC`、Windows PE32+ `.exe`，内联原生 `kova_rt_println_{i64,bool,str,f64}` 零 libc 系统调用
  - **核心类型与指令集补齐**：IEEE-754 `f32`/`f64`（AArch64/x86_64 SSE2/Wasm + L0Fast 位域验证编码器）、静态 `.rodata` + `sym_addr`（`ADRP+ADD` / RIP 相对重定位 + Wasm Data Section）、超寄存器上限栈传递参数（>8 AArch64 / >6 SysV / >4 Win64）、128-bit `v128` SIMD（AArch64 NEON `4S` / x86_64 SSE2 / Wasm SIMD128）
  - **Doc 10 逐层形式化验证闭环**：Track B 离线穷举有界 `QF_BV` 规则与 5 架构编码器可逆性证明器（`verify/rule_prover.taut` + `kova verify-rules`，经 `linear record RuleCertBuilder` 签发 SHA-256 证书）与 Track C 独立 Kildall 符号 Post-RA 数据流校验器
  - **Ring 2 可选模块**：`kova-mod-simt`（`mod_simt/simt.taut` + `kova emit-gpu`，生成 WebGPU WGSL / Apple Metal MSL / SPIR-V 汇编，支持 `ptr<shared>` 与 `barrier.block`）与 `kova-mod-gc`（`mod_gc/stackmap.taut` + `kova emit-stackmap`，经 `linear record UnsealedStackMap` 签发二进制 `KSM0` 安全点栈图）
  - **DWARF v4 `.debug_line` 发射器**（`backend/dwarf.taut`，`linear record UnsealedDwarfLineTable` 单调 PC 门禁）
  - **`taut-lang/taut --backend kova` 全语言集成**：支持 `Int`/`Bool`/`Float`/`Text`/POD `Record`/`Tuple`/`Enum`/`inout`/>8 参数/多跳尾调用/零 `cc` 直出及 `--lib obj|static|shared`、`--target wasm32|riscv32|xtensa|x86_64-*` 交叉编译

---

## Phase 6：生产级完备化、硬件仿真验收与深度生态整合（`kova 0.7.0` — 已完成 ✅）
- [x] **KIR 核心原语补齐**：新增间接调用（`call_indirect`）、原生多路跳转表（`switch`）、可写全局段（`data.mut` / `bss`，`@ffi.repr(UInt8) DataKind`）与原子访存（`atomic_load`/`store`/`add`/`cas`，`@ffi.repr(UInt8) MemOrder`），全链路贯通 Parser/Printer/Binary `.kbc`/Verifier/Oracle/Optimizer/Legalizer 与全部 5 大后端
- [x] **5 架构后端 & 3 OS 可执行/目标格式升级**：
  - AArch64 `BLR` + PC 相对 32-bit 跳转表（`ADR+LDRSW+ADD+BR`）+ ARMv8 LL/SC 原子指令（`LDAR`/`STLR`/`LDAXR`/`STLXR`/`CLREX`）+ Mach-O `__DATA,__data` / RW `__DATA` 段（通过 `codesign --verify -v`）；全部 8 个 AArch64 ISA 生成器已升级为 Taut PR #191 `pub pure fn unquote_ident(nm)(...)` 语法（100% L0Fast / 0 L1-Z3）
  - x86_64 `CALL rm` + RIP 相对跳转表（`LEA+MOVSXD+ADD+JMP`）+ `LOCK XADD`/`LOCK CMPXCHG`/`MFENCE` + ELF64/PE-COFF `.rodata`/`.data` 段重定位 + **Windows PE32+ `.exe` 真实 `kernel32.dll` `.idata`/IAT 导入表与 `_start` 跳板**
  - RV32IM + RV32A（`AMOADD.W`/`LR.W`/`SC.W`）+ RV32F（`+f` `f32`）与 Xtensa ESP32-S3（`CALLX8`/`S32C1I`/FPU `+fp`）+ Ring 2 Wasm32 Table/Elem `call_indirect` + 线性内存 `.data`/`.bss`
- [x] **优化器、寄存器分配与 DWARF v4 调试信息**：
  - 单遍纯函数内联器（`opt/inline.taut`，Ring-0 强制 Post-Pass Verify）
  - 调用边界分池（`caller_free` + `callee_free`）与循环权重驱逐寄存器分配器（`backend/regalloc.taut`，全量经独立 Kildall 符号 Post-RA 校验器证明）
  - DWARF v4 全套调试段发射器（`.debug_abbrev`/`.debug_info`/`.debug_line`/`.eh_frame` CIE+FDE，`backend/dwarf.taut` + `kova compile --debug`），通过 Apple `xcrun llvm-dwarfdump --verify` **零错误校验**
- [x] **`kova-link` 外部 `.o`/`.a` 静态归档支持**：纯 Taut Unix `ar` 归档解析器（支持 GNU `/` 与 macOS/BSD `#1/N` 长文件名）、Mach-O 64 / ELF64 外部符号检视器（`kova inspect`）与 Fail-Closed 外部符号闭包校验
- [x] **生产级 `libkova` C-ABI 动态/静态库（ABI v0.7.0 = 700）**：导出 `kova_verify_kir_cstr`、`kova_compile_kir_file`、`kova_build_exe_file`、`kova_jit_eval_2_i64`、`kova_verify_rules_count` 等 8 项 C-ABI 符号，`--lib shared` **0 个 `_taut_*` 符号泄漏**、`--lib static --no-runtime` **0 捆绑运行时**，独立 C（含自动生成 `include/kova.h`）与 Rust 宿主实跑验收全绿
- [x] **`tenon-lang --backend kova` Wave 5 升级**：保留纯标量零 `cc` 直出快路径，新增 Perceus 堆 `List`/`Bytes`/动态 `Text`（`++`/`==`）、堆返回 `Record`/`Enum`、`impl` 方法调用、完整 `CORE_SYSCALLS` 直调及多路 `match` 自动降级为原生 KIR `switch` 跳转表（`taut-llvm` 4/4 + `taut-cli --test kova_backend_e2e` 4/4 全绿）
- [x] **真机硬件仿真与 CI**：落地 `scripts/run_qemu_tests.sh`（Apple Silicon 原生 RW `__DATA` 原子可执行 + `codesign`、`qemu-system-riscv32 -machine virt` 裸机真跑、`qemu-system-xtensa -machine sim` 裸机真跑、`wasmtime` + `Node.js`、`llvm-dwarfdump --verify`）与 `.github/workflows/ci.yml` 三平台 CI 流水线

---

## Phase 7：架构巩固重构、多类 FPR、真实 `.o`/`.a` 二进制合并与 Stage-1/Stage-2 自举（`kova 0.8.0` — 已完成 ✅）
**实测交付（`kova 0.8.0`）**：`9,082` 条编译期形式化证明（`8,869 L0-fast + 213 L1-Z3`，SHA-256 验证收据零污点 `taint_reasons == []`）、`41/41` AOT 零泄漏测试（全部 `live=0`），完成全栈架构巩固与 **17,500 行 Kova 编译器自身的 Stage-1/Stage-2 100% SHA-256 比特级自举不动点**：
- [x] **目标中立边界与核心文件拆分**：抽取 `backend/emitted.taut`（消除对特定架构的倒置依赖）、升级 `.ktpk` v2 完整 `AbiSpec`（消除 `isel`/`regalloc`/`post_ra_verify` 硬编码架构分支）；拆分 `backend/post_ra_verify.taut`、共享支配树 `opt/dom.taut` 及模块化可执行发射器 `backend/exe_{common,macho,elf,pe}.taut`
- [x] **多寄存器类 `GPR`/`FPR` 原生浮点码生成**：`FPR_REG_BASE = 64` 独立寄存器银行（`d0..d7`/`d8..d15` 与 `xmm0..xmm7`），AArch64/x86_64 直接发射原生 FP 运算与 C-ABI 浮点传参，零 GPR-FP 往返搬运，全量经 Kildall 符号后验校验器验证
- [x] **多块 CFG 拼接内联、寻址模式融合与 LLVM 实测基准**：`opt/inline.taut` 支持多块 CFG 拼接与块参数重写，`isel` 融合 `M_ADD_IMM`/`M_SUB_IMM` 与 `[base + #disp]` 偏移寻址；Apple Silicon `-O2` 实测（`scripts/bench_vs_llvm.sh`）在浮点（`273.4ms` vs `278.1ms`）与内联（`282.4ms` vs `293.5ms`）基准均超越 LLVM `-O2` 且产物体积小 **2×**
- [x] **全平台调试/异常元数据、Ring-2 无栈协程与 `RV64GC`**：DWARF v4 扩展至 Mach-O + ELF64（AArch64/x86_64）并补齐 `DW_TAG_formal_parameter`（三者均通过 `xcrun llvm-dwarfdump --verify: No errors.`）；Win64 PE-COFF 发射真实 `.xdata`/`.pdata` SEH 展开信息（`llvm-objdump -h -r` 通过）；新增 Ring-2 `mod_coro/coro.taut` 无栈协程状态机降级、`abi/lower_call.taut` Kova-ABI `sret` 桥接与 `target/riscv64.taut`（`RV64GC` LP64D Target Pack）
- [x] **真实外部 `.o`/`.a` 二进制段合并（零 `ld64`）**：`backend/ext_link.taut` 支持直接提取 Mach-O 64 / ELF64 `.o` 与 Unix `.a` 静态归档的代码/只读/可写数据段及 Clang `-O2` 分离式 `PAGE21`/`PAGEOFF12` 重定位，经 `kova exe --ext` 实现与 C/Rust 静态库的双向跨目标调用与零 `ld64` 签名直出（3.4 ms 通过 `codesign --verify -v` 原生执行）
- [x] **Taut `--backend kova` 全语言升级与 Stage-1/Stage-2 比特级自举**：升级 `tenon-lang/crates/taut-llvm/src/kova/`（每记录字段布局 + 失败关闭 `field_slot_checked` 槽位门禁、闭包捕获、`Float.from_bits`/`f32_to_bits`、H10 `with_bytes_slice`/`with_text_cstr`、`@ffi.c_src` 伴随 C 链接），同步修复实战捕获的 AArch64 >32KB 栈帧 UXTX 寻址、`M_MUL_OVF` 溢出寄存器别名、±16MB PIC 函数指针及 `regalloc` 关键边后向活区间分配缺陷——`taut build main.taut --backend kova` 成功自举编译全部 822 个函数 / 6.99 MB KIR，且 Stage-0 与 Stage-1 产物在 `-O0`（`1,951,296B`）与 `-O2`（`4,346,368B`）下均达成 **100% SHA-256 比特级一致**
- [x] **CI 验证收据与防回归闭环**：`.github/workflows/ci.yml` 接入 `taut check --tests --receipt-out` SHA-256 验证收据零污点审计与零 `ld64` 外部 C `.a` 合并执行验收

---

## Phase 7.5：架构打磨 — 严格 DAG、`-O2` 体积/并行优化、统一 `RV32/RV64GC` 与 `.kbc` 进程内 FFI（`kova 0.8.1` — 已完成 ✅）
**实测交付（`kova 0.8.1`）**：`9,479` 条编译期形式化证明（`9,267 L0-fast + 212 L1-Z3`，SHA-256 收据零污点 `taint_reasons == []`）、`42/42` AOT 零泄漏测试（全部 `live=0`）、`6/6` 真机与仿真验收全绿：
- [x] **严格拓扑无环 DAG 边界**：将共享 Cooper-Harvey-Kennedy 支配树下沉至 `ir/dom.taut`（`ir/verify`/`opt/mem2reg`/`opt/aegraph` 共用，删除 ~300 行重复实现），LICM 独立为 `opt/licm.taut`；`backend/emit_wasm.taut` 迁入 Ring-2 `mod_wasm/wasm.taut`，`target/hooks_wasm.taut` 迁入 `backend/hooks_wasm.taut`；瘦身 `backend/linker.taut`（经 `pipeline.compile_module_for_target`，本地 import 从 22 降至 10），55 个库文件 / 12 个包零环零上行泄漏
- [x] **寄存器压力感知 `mem2reg` + 内联预算收敛 + 多线程并行 `-j8` 接入 CLI/`libkova`**：`opt/mem2reg.taut` 对超大 CFG 优先提升不变槽位并按使用频次限制可变 IDF 槽位，`opt/inline.taut` 增加调用频次与调用方增长预算（同时修复单块多参内联 `OP_PARAM` 索引读取 `arg0` 缺陷），`backend/par_cache.taut` 接入线性 `sync.LinearTaskScope` + `chan_bounded` 生产级并行后端——17,500 行自举模块 `-O2` 产物体积从 `4.35 MB` 缩减至 **`1.91 MB`（-56.0%）**，编译耗时从 `6.29 s` 降至 **`1.48 s`（提速 4.25×）** 且 `-j1 == -j8` 比特一致
- [x] **统一 XLEN 参数化 `RV32/RV64GC` 发射器与 `qemu-system-riscv64` 真跑**：合并 `backend/emit_rv.taut`（`emit_rv32_module` + `emit_rv64_module`），补齐 16 个 L0Fast 位域验证 RV64D/A/I 编码器、64 位立即数构造、原生 LP64D 双精度浮点寄存器与 ELF64 `EM_RISCV`（`e_flags=4`），接入 `scripts/run_qemu_tests.sh` `[6/6]` 在真实 `qemu-system-riscv64 -machine virt` 实跑输出 `KOVA_RV64_QEMU_PASS:97`
- [x] **Taut ↔ Kova 升级为 `.kbc` 二进制通道 + 进程内 `libkova.dylib` FFI + `lower.rs` 模块化**：将 `tenon-lang/crates/taut-llvm/src/kova/lower.rs`（3,726 行）无损拆分为 `types.rs`/`calls.rs`/`lower.rs`，新增 Rust `.kbc` 编码器 `kbc.rs`（与 `kova` 比特一致、线缆体积 -42%）、零依赖 `dlopen`/`dlsym` 进程内加载器 `ffi_bridge.rs`（优先调用 `libkova` `kova_compile_file`/`kova_build_exe_from_file`，无库时优雅回退 CLI）、`TautObj` 兼容闭包与多线程 `chan_bounded`/`chan_recv` 桥；Stage-1 自举编译器自身以 **`-j8` 8 线程并行**编译 865 个函数，与 Stage-0 `-j8` 及 Stage-1 `-j1` 达成 **100% SHA-256 比特级一致**
- [x] **Taut D-26 Go 风格纯目录即包全仓重构（`kova 0.8.2`）**：全仓 58 个 `.taut` 源文件按 Go 风格重组为 27 个纯目录包（`guard`/`ir`/`abi`/`opt`/`target` + 5 个独立可插拔 ISA 子包 `target/{aarch64,x86_64,riscv32,riscv64,xtensa}` + 分层 `backend/{mir,codegen,emit/{a64,x64,rv,xtensa},obj,pipeline,link}` + Ring-2 `mod_{wasm,simt,coro,gc}` + `tck`/`verify` + 独立入口包 `libkova/`），彻底移除同包文件间 `import` 与重复私有辅助（`contains_i32`/`is_callee_saved`），并升级至 `std.collections` 强类型 `Bytes.new(0)`/`write_u32_le(UInt32)`；全库形式化证明跃升至 **`11,447` 条**（`11,057 L0-fast + 390 L1-Z3`，`taint_reasons == []`），42/42 AOT 零泄漏、6/6 QEMU/硬件验收及 Stage-1 `-j8` 8 线程自举 SHA-256 固定点全部通过

---

## Phase 8：D-27 元编程精简底座、热循环性能优化、完整 RV64C/LSE/AVX2/PIE 与动态 `.ktpk` 生态（`kova 0.9.0` — 已完成 ✅）
**实测交付（`kova 0.9.0` @ Taut D-27）**：`11,972` 条编译期形式化证明全绿（`11,583 L0-fast + 389 L1-Z3`，零污点收据 `taint_reasons == []`）、`46/46` AOT 零泄漏测试（全部 `live=0`）、`6/6` 真机/QEMU 验收全绿、Apple Metal `.air` 编译 + C/Python3/Rust 三语言 `libkova` 绑定实跑通过，**Stage-1 `-j8` 自举产物体积进一步缩减至 `1.85 MB`（904 函数）并保持 100% SHA-256 比特级不动点**：
- [x] **Phase A（D-27 精简底座）**：`.ktpk` 协议升级至 v3，引入 64-bit 可扩展 `feat_bits` 能力位掩码、`@derive(FromRepr, Name) @ffi.repr(UInt8) pub enum MirOp`（66 操作码零分配自省）、`backend/mir/encode_table.taut` 通用 `.ktpk` 查表发射器（逆序扫描使 Overlay 自动覆盖基础指令，显著消减各后端样板 `match`）、`@guard.opt_pass`/`@guard.codegen_pass` 编译期纯度门禁（`KOVA003`/`KOVA004`），以及 D-27 `pack_bits[UInt32/UInt16/UInt8]` + Stage-1 `comptime` ISA 生成器（100% L0Fast 证明）
- [x] **Phase B1（热循环性能与 AArch64/x86_64 指令集扩展）**：`isel.taut` 升级为真正无环拓扑 `emit_parallel_copies`（零临时寄存器处理无环赋值、单临时打破真环）、融合比较跳转 `M_CMP_BR`（全 4 架构直发单条条件分支 + fallthrough 消除）、`FLAG_NSW` 立即数算术折叠；新增 `backend/codegen/peephole.taut`（`M_MUL + M_ADD -> M_MADD` 融合与恒等清理，全量经 Track-C Kildall 符号后验校验）；新增 AArch64 `MADD`/`CLZ`/`RBIT` 与 `+lse` Overlay（单指令 `LDADDAL`/`CASAL`），x86_64 scaled `LEA`/`+bmi1`（`LZCNT`/`TZCNT`/`POPCNT`）/`+avx2` VEX3 编码器（`VPADDD`/`VPMULLD`/`VFMADD213SD`）
- [x] **Phase B2（完整 RV64GC 与 Xtensa 扩展）**：落地 `pack_bits[UInt16]` 16-bit RV64C 压缩指令（`C.MV`/`C.LI`/`C.ADD`/`C.ADDI`/`C.LDSP`/`C.SDSP`/`C.JR`/`C.ADDI16SP`）与 `+zbb` Overlay，在真实 `qemu-system-riscv64 -machine virt` 实跑压缩机器码输出 `KOVA_RV64_QEMU_PASS:97`（`.text=170B`）；新增 RV64 独立 `ELF64 ET_EXEC`（`e_flags=0x5`）与 `kova exe ... riscv64`；补齐 Xtensa `LOOP`/`LOOPNEZ`/`LOOPGTZ` 硬件循环、LX7 硬件 `FDIV` 序列及 `+esp-pie` 128-bit AI SIMD 编码器
- [x] **Phase C1/C2（`.kplat`、`kova-builtins` 与运行时外部 `.ktpk` 动态加载）**：新增 `backend/link/kplat.taut`（6 套声明式 `.kplat` 平台符号桩 + 按需纯 KIR `kova-builtins` 生成器 `__kova_{mul,udiv,sdiv}_i32`，零 `libgcc` 实跑裸机 `rv32i` 与 Apple Silicon `MAP_JIT`）；落地 `pipeline.compile_module_with_pack`、`kova pack-export <profile> <out.ktpk>`（13 种内置与 Overlay 配置）与 `kova compile --target-pack <file.ktpk>`，实测动态加载 `aarch64.ktpk` 与内置后端 SHA-256 比特一致，动态加载 `aarch64+lse.ktpk` 零重编译切换 `LDADDAL`/`CASAL`（体积 `-47%`）
- [x] **Phase C3（Ring-2 真实端到端验收与多语言 `libkova` 生态）**：升级 `mod_simt/simt.taut` 支持多基本块结构化 `switch (_bb)` Apple Metal MSL，经真实 **`xcrun -sdk macosx metal -c`** 零错误编译为 `3,552B` `.air` GPU 着色器；新增 `examples/ffi_host/test_ksm0_reader.c` 真实 C 宿主解析验证 `KSM0` GC 安全点栈图；3 阶段无栈协程 `mod_coro` 原生 Apple Silicon `MAP_JIT` 实跑通过；交付 `bindings/kova.pc.in`、`bindings/python/kova.py` 与 `bindings/rust/kova-sys/` 三语言绑定并实测全绿

---

## Phase 9：全仓 D-27 精简重构、通用优化与高级代码生成（`kova 0.10.0` — 已完成 ✅）
**实测交付（`kova 0.10.0`）**：`12,497` 条编译期形式化证明全绿（`12,082 L0-fast + 415 L1-Z3`，零污点收据 `taint_reasons == []`）、`50/50` AOT 零泄漏测试（全部 `live=0`）、`6/6` 真机/QEMU 验收全绿，**938 函数 Stage-1 `-j8` 自举产物体积进一步缩减至 `1.48 MB`（`-O2 -j8` 仅 `614 ms`，100% SHA-256 比特级不动点）**，Apple Silicon 基准实测 **`bench_fp` 8.2 ms（≈LLVM 8.0 ms，较 v0.9.0 提速 3.76×）**、**`bench_inline` 13.0 ms（反超 LLVM 15.3 ms 达 15.0%）**：
- [x] **彻底清理早期语言 workaround**：全部 5 个 ISA 目标包（`aarch64`/`x86_64`/`riscv32`/`riscv64`/`xtensa`）全量升级至 D-27 `pack_bits` + Stage-1 `comptime` 表生成器（100% L0Fast 证明）；`ir/types.taut` 新增 `@derive(FromRepr, Name) @ffi.repr(UInt8) enum KirOp` 与 `comptime for` 展开 `match`（`is_licm_hoistable_op`）；`tck/sim_rv32.taut` 与 `tck/sim_x64.taut` 重构为 `match`；`main.taut` 拆分为 `main.taut` + `cli_compile.taut` + `cli_tools.taut`；`main_test.taut` 改用 Taut 原生自动 dedent 三引号多行文本 `"""..."""`
- [x] **自然循环分析、通用纯表达式 LICM、浮点 `mem2reg` 与轻量别名分析（`mem_opt`）**：新增 `opt/loop_info.taut`（CHK 自然循环发现与深度分析）；`opt/mem2reg.taut` 扩展支持 `f32`/`f64` 浮点栈槽 SSA 提升；`opt/inline.taut` 放宽至 8 块多块内联；`opt/licm.taut` 升级为定点通用纯表达式 LICM（自动外提 `fmul`/纯算术链至支配前导块）；新增 `opt/mem_opt.taut` 实现基本块内 Store-to-Load 转发、冗余读 CSE 与死写消除（严守 `FLAG_VOLATILE`/`TY_PTR_MMIO`/`OP_BARRIER` 内存栅栏）
- [x] **多节点模式选指、精确回边合并 RA 与 Pre-RA 列表调度器**：新增 `M_ADD_SHL`/`M_SUB_SHL`（AArch64 移位加减 & x86_64 缩放 `LEA`）与 `M_ADD_OVF_IMM`/`M_SUB_OVF_IMM`（硬件溢出标志立即数加减，彻底消除循环内常量 `#1` 占寄存器）；`backend/codegen/regalloc.taut` 升级为 **62-bit 位图精确后向 CFG 数据流活跃性 + 后置精确回边拷贝合并 + 精简 `used_callee`**（消除热循环全部 `mov` 与多余 callee-saved 溢出，100% 经 Track-C Kildall 符号后验校验）；新增 `backend/codegen/sched.taut` 基本块纯指令窗口列表调度器（精确 RAW/WAR/WAW 依赖掩码 + 关键路径延迟优先级）
- [x] **轻量 4 通道 SLP 自动向量化（`opt/autovec.taut`）**：自动识别基本块内同构 4 通道非陷阱 `i32` `OP_ADD`/`OP_MUL` 计算树并多级串联打包为可移植 `OP_V128_*` 向量管线，自动对接 AArch64 NEON（`mul.4s`/`add.4s`）、x86_64 SSE2（`pmulld`/`paddd`）与 Wasm32 SIMD128，经 KIR 预言机 + Apple Silicon `MAP_JIT` + Wasm32 实测全绿
- [x] **4 阶段单调 Pass Manager、If-Conversion、循环旋转、精确 IV-LSR 与冷区 Trap 外置（`kova 0.10.1`）**：建立 `opt/pipeline.taut` 4 阶段单调防冲突优化管线（Stage 0 `mem2reg`→`mem_opt` / Stage 1 `inline`→`cfg_opt` / Stage 2 `licm`→`loop_opt`→`autovec` / Stage 3 `aegraph`，支持 `verify_each` 逐 Pass 验真）；新增 `opt/cfg_opt.taut`（空跳板穿透、同目标菱形 `br`→`OP_SELECT` 无分支化简、单前驱块合并）、`opt/loop_opt.taut`（经典顶测循环旋转为底测单分支循环 + 保持全 64-bit 精确溢出陷阱语义的 `init = c0*C - C; add.ovf` 归纳变量强度削减）、`isel.taut` 零跳板旋转循环自回边选指，以及 AArch64/x86_64 函数尾共享冷区 Trap 外置（`b.vs`/`b.ne`/`cbz`/`jo` 热路径零 taken-branch 气泡）——`12,870` 条形式化证明全绿、`51/51` AOT 测试 `live=0`、959 函数 Stage-1 `-j8` 自举不动点 589 ms 比特一致，Apple Silicon 基准实测 `bench_int` `13.2 ms`（≈LLVM `12.7 ms`）、`bench_fp` `8.4 ms`（≈LLVM `7.9 ms`）、`bench_inline` **`8.2 ms`（快于 LLVM `14.8 ms` 1.80×）**
- [x] **集中策略调参 `OptTuning`、硬件预算感知、Go 风格 `.kpgo` PGO、`-g` 精确 Trap 与自动调参器（`kova 0.11.0`）**：在 `.ktpk` v3 增设客观硬件事实 `FEAT_IN_ORDER`（RV32/RV64/Xtensa）与 `pack_safe_gpr_budget`，在不破坏 `opt → target` 零依赖严格 DAG 边界的前提下，通过 `pipeline.resolve_tuning` 顺序叠加「模式默认（`-O2`/`-Oz`/`-g`）→ 硬件预算收敛（x86_64 窄 GPR 自动收紧 `lsr_max_loop_params=2`/`licm_max_nonconst=3` 防溢出退化，顺序核自动启用 Pre-RA 调度，乱序核默认关闭）→ 用户 `--tune k=v,...` 覆盖」；新增 Go 风格离线采样 `opt/pgo.taut`（`.kpgo`：`fn`/`edge`/`branch`，仅作用于热点边内联、偏置分支跳过 If-Conversion 与热函数 LSR 预算）；`-g` 调试期在 AArch64/x86_64/libkova 自动关闭冷区 Trap 合并以保留逐条精确崩溃 PC；CLI 开放 `--tune`/`--pgo`/`--print-tuning` 并交付零依赖两轮自动调参脚本 `scripts/autotune.py`（每轮 Fail-Closed 校验输出比特一致，顺带修复 `tck/sim_x64.taut` `0x01`/`0x29`/`0xf7` 溢出包裹语义缺陷）——`12,959` 条形式化证明全绿、`52/52` AOT 测试 `live=0`、985 函数 Stage-1 `-j8` 自举 100% SHA-256 比特一致（`1.49 MB`），Apple Silicon 稳态基准 `bench_int` `13.7 ms`（==LLVM）、`bench_fp` `8.3 ms`（≈LLVM `8.2 ms`）、`bench_inline` **`7.7 ms`（快于 LLVM `15.0 ms` 1.95×）**

---

## Phase 10：生产级完备化、动态直出、64-Bit Z3 证明与四平台多架构 CI（`kova 1.0.0` — 已完成 ✅）
**实测交付（`kova 1.0.0` 正式版）**：`13,621` 条编译期形式化证明全绿（`13,164 L0-fast + 457 L1-Z3`，SHA-256 收据零污点 `taint_reasons == []`）、`53/53` AOT 零泄漏测试（全部 `live=0`）、`76` 个源文件 / `31` 个纯目录包严格无环 DAG、`6/6` 真机与 QEMU 验收全绿，**1,041 函数 / 9.05 MB KIR Stage-1 `-j8` 自举不动点 100% SHA-256 比特一致（`1.68 MB` 原生二进制）**：
- [x] **代码生成与优化增强**：新增 `M_LOAD_IDX`/`M_STORE_IDX` 基址+变址寻址（10 条 AArch64 100% L0Fast `pack_bits[UInt32]` 编码器 + x86_64 SIB 变址）与三操作数 `M_FMADD` 融合（AArch64 `FMADD` / x86_64 AVX2 `VFMADD213SD` + SSE2 回退 / Xtensa `MADD.S`）；统一 `mir.mir_has_aux0_vreg` 单一真源并强化 RA `fs2_fallback` 与 Kildall 符号后验校验；新增溢出与奇数迭代安全 2× 有界循环展开（`unroll_max_insts`）
- [x] **持久化磁盘缓存、确定性内置采样与跨平台动态链接直出**：新增 SHA-256 内容寻址持久化磁盘 `KMIR` v1 缓存（`backend/codegen/disk_cache.taut` + `--cache-dir`，热编译加速 1.65× 且比特一致）；新增 `kova profile` 零开销旁路采样器与 `scripts/pgo_collect.py`（`kir` / `macos-sample` / `linux-perf`）；新增零 `cc`/零 `ld` **跨平台原生动态链接可执行直出**（`backend/link/exe_dyn.taut` + `kova exe --dynamic`：macOS ARM64 `LC_DYLD_INFO_ONLY` + `__stubs`/`__got` + SHA-256 签名实调 `/usr/lib/libSystem.B.dylib` `_strlen == 10`、Linux ELF64 `PT_INTERP` + `PT_DYNAMIC` + `DT_RELA` `GLOB_DAT`、Windows PE32+ 多 DLL `.idata` IAT）；新增零膨胀 `SrcLocTable` 行号旁表与逐指令 DWARF v4 `.debug_line`（`llvm-dwarfdump --verify` 0 错误）
- [x] **Track-B+ 64-Bit Z3 SMT-LIB2 证明器与优化差分 Fuzzer**：新增 `verify/smt_export.taut` + `kova verify-rules --emit-smt <dir>` + `scripts/verify_smt_z3.py`，在真实 Z3 中对全部 2⁶⁴ 输入证明 4 条无界核心定理（3 组 `QF_BV` + 2 组 `QF_NIA`）并精确证伪负向健全性对照（5/5 PASS）；新增 `tck/opt_fuzz.taut` + `kova fuzz-opt` 结构化多配置差分 Fuzzer（100 模块 × 3 配置 = 300 路 0 偏差）
- [x] **Ring-2 升级、非 Taut 第二前端与四平台多架构 CI/Release**：`mod_simt/simt.taut` 新增二进制 SPIR-V 1.3（`.spv` `0x07230203` + `verify_spirv_binary`）与 CUDA PTX 8.0 `sm_80`；新增真实 C 半空间移动式 GC `KSM0` 演练（`examples/ffi_host/test_gc_coro_runtime.c`，实跑搬移根指针并投毒验真）；交付非 Taut 第二语言前端 `examples/tiny_c_frontend/tinyc_kova.py`（编译 `demo.c` → 原生可执行 `2.24 ms` 返回 `72`）；冻结 [docs/spec/v1.0-stability.md](spec/v1.0-stability.md) 协议规范，扩建 4 平台全架构 GitHub Actions CI（`macos-aarch64` / `linux-x86_64`+QEMU / `linux-aarch64` / `windows-x86_64`）与 `v*` 多平台自动发布流水线（`.github/workflows/release.yml`）
