# 05. 关键架构决策记录（ADRs）

> **状态**：全部 8 项核心架构决策均已拍板定型（`[DECIDED]`）并在 `kova 1.3.4` 中全栈落地验证。

---

## 基础架构决策总览

| ADR | 决策主题 | 最终结论（`[DECIDED]`） | 落地与验收证据（`v1.3.4`） |
| :---: | :--- | :--- | :--- |
| **ADR-00** | **项目命名与产物格式** | **`Kova`**（CLI `kova`、文本 IR `.kir`、二进制 IR `.kbc`、目标包 `.ktpk`、共享/静态库 `libkova`） | 线缆格式与 ABI v700 已冻结于 [docs/spec/v1.0-stability.md](spec/v1.0-stability.md) |
| **ADR-01** | **宿主实现语言（零 C 胶水）** | **100% 纯 Taut 实现**（`taut >= 0.5.0`），核心指令数组采用 16B 平坦 `List[InstData]`；连 `MAP_JIT` 与 CLI OS 适配均用 `@target(os/arch)` 纯 Taut PAL 完成，**0 行 C 胶水** | `20,337` 条 Taut 编译期证明（`taint=0`）；Stage-1 自举编译 `1,427` 函数产出 `1.71 MB` |
| **ADR-02** | **双前端防腐策略** | 以 **`taut-lang/taut`** 为一号标杆前端，同时维护独立非 Taut 的 **Tiny-C 前端**（`examples/tiny_c_frontend/tinyc_kova.py`）与纯 KIR/C/Rust/Python 测试矩阵，严防 Taut-isms 侵入内核 | CI 同时验证 Tiny-C 端到端原生编译（`2.24 ms`）与 C/Rust/Python `libkova` 宿主 |
| **ADR-03** | **峰值性能 vs 编译速度甜点** | 采用 **4 阶段单调管线 + 集中 `OptTuning` + `.kpgo`**，不做重型 Polyhedral 嵌套重组，以极简架构达成 **LLVM `-O2` 级运行性能 + 数倍冷编译提速** | Apple Silicon 5 基准几何均值 **`1.021×` LLVM `-O2`**，冷编译快 **`1.7×–12.5×`**，自编译体积 **-55%** |
| **ADR-04** | **Target Pack 逃生钩子与扩展** | 声明式 `.ktpk v4`（128-bit `feat_lo/feat_hi` + KISLE + `CiscEncDesc`）覆盖 95% 架构逻辑；其余走有界 Gas `hooks.wasm` 与 Tier-4 `OP_TARGET_OP` / `@target_dispatch` | 6 大内置架构 + 动态 `--target-pack` 与内置后端 SHA-256 比特一致；`1,744/1,744` Lean 4 编码器证明 |
| **ADR-05** | **反偏见异构验证组合** | 早期即同步引入 **AArch64 + Xtensa ESP32-S3（窗口寄存器/后向 `L32R`/硬件循环/Harvard）+ RISC-V 32/64GC（16-bit RVC/Overlay）** 并行压测，随后补齐 x86_64 与 Wasm32 | 6/6 真机与 QEMU（RV32/RV64C/Xtensa）+ Wasmtime + DWARF v4 实测全绿 |
| **ADR-06** | **零外部工具链内置链接器（`kova-link`）** | 内置内存直通静态/动态链接器、`.kplat` 符号桩与纯 KIR `kova-builtins.kbc`，直接产出可执行文件（含 macOS ad-hoc `codesign`）与 `--shared` 共享库（`.dylib`/`.so`/`.dll`） | 5 平台 CI 原生实跑静态/动态可执行与共享库，零 `cc`/`ld` 依赖 |
| **ADR-07** | **三圈层边界与 Ring-2 优先级** | 严守 Ring 1 核心边界，绝不做第二个 MLIR；将 Wasm、SIMT GPU、精确 GC 安全点栈图、多方言零外链汇编器隔离为按需零侵入 Ring-2 模块（无栈协程切分归属语言前端 / `taut-kit/coro_kit`） | `mod_wasm`、`mod_simt`（WGSL/MSL/SPIR-V 1.3/CUDA PTX）、`mod_gc`（`KSM0`）、`mod_asm`（GAS/Intel/NASM/Plan 9）全部独立验收通过 |
| **ADR-08** | **正交 ABI 与跨语言形式化服务** | 将 ABI 拆为 `CallConv × PreserveMode(most/all) × ctx(0..3) × pinned_regs` 四个正交维度，并开放三档 `kova check`（`off/bugfind/strict`）与 Alive2 风格 `kova verify-equiv` | 7 类 UB（含 Class 6c `load.invariant` 别名矛盾）与 Z3 `QF_BV` 等价证明已全面上线 |

---

## 演进原则备忘

- **保持单一管线**：绝不裂变多套 ISel 框架；新硬件扩展优先以 `.ktpk v4` 能力位与编码表接入。
- **严守包 DAG**：持续由 CI 守卫 `0` 循环依赖、`0` `opt → target` 泄漏、`0` Ring-1 → Ring-2 上行依赖。
- **历史记录查阅**：早期 Phase 0.5 宿主可行性原始探针数据留存于 [09-phase0.5-spike-report.md](09-phase0.5-spike-report.md)，完整里程碑演进见 [roadmap.md](roadmap.md)。
