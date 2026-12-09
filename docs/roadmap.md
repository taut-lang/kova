# Kova 演进路线图（Phased Roadmap）

本路线图采用**“尽早端到端闭环 + 尽早引入异构架构压测”**的工程策略，避免陷入写两年 IR 却吐不出一行机器码的学术陷阱。

---

## Phase 0：架构规范与关键决策收敛（当前阶段）
- [x] 确认项目命名：**Kova**
- [x] 完成核心问题剖析、总体分层架构、近五年新语言全景调研、Taut 双向赋能评估与零配置跨平台链接体系（Docs `00` ~ `08`）
- [ ] 讨论并敲定 [05-decisions-and-open-questions.md](05-decisions-and-open-questions.md) 中的关键架构决策（宿主语言、目标甜点、MVP 架构集、Ring 2 优先级等）
- [ ] 冻结 `KIR v0.1` 规范、`KISA/KABI/KISLE v0.1` 语法草案与 `Target Contract v0.1` 接口定义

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

## Phase 3：异构硬件极限检验 — `ESP32 / Xtensa` 与 `RISC-V Overlay`（~6–8 周）
**目标**：用现实世界最棘手的嵌入式架构验证 Kova 的“反偏见架构”绝非纸上谈兵。
- [ ] 核心通用嵌入式后端 Pass 实现：
  - Constant Island / Literal Pool Placement Pass
  - Instruction Compression & Branch Relaxation Pass
  - 多地址空间合法化（如 IRAM 32-bit 对齐访问降级）
  - 窗口寄存器文件约束接入 RA 与 Frame Lowering
- [ ] **树外（独立仓库风格）编写 `xtensa-esp32.ktpk`**：不修改 Kova 核心代码一行，完成编译、ELF/BIN 生成，并在 QEMU-ESP32 或真实 ESP32 开发板上跑通 Blinky + 计算基准！
- [ ] 编写 `riscv32` 基础包 + 私有扩展 Overlay 包，验证组合叠加机制
- [ ] 接入可选 `hooks.wasm` 沙箱接口，用硅片勘误（Errata）补丁验证跨平台插件路径

---

## Phase 4：性能飞跃与形式化验证闭环（~8–10 周）
**目标**：补齐生产级优化与自动化正确性堡垒。
- [ ] Tier 1 融合前向优化器 + Tier 2 **`aegraph`**（单遍 GVN + 代数重写 + LICM + 目标代价提取）
- [ ] 完整 SSA 压力感知寄存器分配器（`SsaRA`，含活跃区间拆分、合并、重物质化）
- [ ] `-Oz` 嵌入式代码体积优化模式 + 通用 Hardware Loop Pass
- [ ] **`kova-tck` 自动化验证套件**：`.kisa` 自动生成功能仿真器 + 结构化 IR Fuzzer + 可选 SMT（Bitwuzla/Z3）选指规则等价性校验
- [ ] 函数级并行调度器、BLAKE3 内容寻址增量缓存与 **`kova-link` 函数级增量修补链接**（完整打通 macOS / Linux glibc-stub & musl / Windows PE-COFF `.exe`/`.lib` 零外部工具链交叉编译矩阵）
- [ ] 统一 **CFG Structurizer** + `kova-mod-wasm`（Wasm32/64 + `v128` SIMD）与 `kova-mod-simt`（GPU 收敛分析 + Metal/CUDA/SPIR-V/WGSL/ROCm Target Packs）原型

---

## Phase 5：Ring 2 正交组件扩展与生态桥接
- [ ] `x86_64`（SysV & Win64）完整 Target Pack
- [ ] 按需解锁 Ring 2 可选模块（零侵入 Ring 1 Core）：
  - `kova-mod-comptime`（嵌入式解释器 + Tier-0 JIT 库接口）
  - `kova-mod-wasm`（结构化控制流 + Wasm TailCall / WasmGC 管线）
  - `kova-mod-gc`（Safepoint + 精确 StackMap 发射）
  - `kova-mod-coro`（无栈状态机拆分 + 跨架构栈切换原语）
  - `kova-mod-simt`（SIMT 收敛分析 + 异构 GPU/NPU Target Pack 验证）
- [ ] `llvm2kir` 导入器（子集起步）与 C 前端 / 自研语言前端集成
- [ ] Target Pack Registry 规范与 `kova target add` 包管理体验
- [ ] 与 LLVM `-O0`/`-O2`/`-Oz` 的公开编译速度、运行性能、代码体积与新架构接入工作量全面基准报告
