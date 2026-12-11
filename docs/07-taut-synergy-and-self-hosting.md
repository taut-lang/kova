# 07. 与 Taut 的双向赋能、内置高速链接与纯 Taut 自举落地

> **当前状态**：本文设计的全部架构路线已在 `kova 1.3.4` 与 `taut-lang/taut`（`--backend kova`）中全栈落地。Kova 现为 **100% 纯 Taut 实现（0 行 C 胶水）**，并已达成 Stage-0（LLVM）与 Stage-1（Kova 自编译）的 **100% SHA-256 比特级自举不动点**。

---

## 一、Taut 的后端诉求与 Kova 通用防腐映射

`taut-lang/taut` 通过接入 Kova（`taut build --backend kova`，并支持静态链接 `libkova.a` 零子进程调用），以单一可验证后端逐步统一编译速度、跨平台直出、GPU 降级与形式化可信链。与此同时，Kova 严格拒绝任何 Taut 专有概念泄漏进核心 IR：

| Taut 的真实诉求 | Kova 的**语言无关**通用架构能力 | 归属层级 | 同样受益的其他语言 |
| :--- | :--- | :--- | :--- |
| **极速编译 + 增量缓存** | 16B 平坦 Arena、无锁函数级并行（`-jN`）、持久化 `KMIR` SHA-256 磁盘缓存（热编译 1.65×）与 ICF 去重 | Ring 1 Core | Rust、Zig、Mojo、MoonBit |
| **零外部链接器直出** | Layer 4.5 **`kova-link`**：内存直通静态/动态可执行与 `--shared` 共享库（Mach-O+`codesign`/ELF64/PE32+） | Ring 1 Core | 所有系统语言与嵌入式工具链 |
| **C 级性能 + 极小体积** | 4 阶段单调优化器（AEGraph/VRP/LICM/LSR/2×Unroll/AutoVec）、CFG 跨调用 RA 与 `.kpgo` PGO；Stage-1 仅 **`1.71 MB`** | Ring 1 Core | 嵌入式 MCU、Wasm、系统服务 |
| **Checked Overflow + 证明擦除** | 一等 `add.ovf`/`sub.ovf`/`mul.ovf`（硬件溢出标志）与 `FLAG_NSW` / `OP_ASSUME` 透传 | Ring 1 Core | Rust、Swift、Zig |
| **MVS + Perceus RC 快路径** | 通用 `FLAG_NOALIAS`/`FLAG_NOESCAPE`/`FLAG_INVARIANT`、`br.hot`/`br.cold` 冷块下沉与正交 `preserve(most)`（**Core 零 Perceus 概念**） | Ring 1 Core | Hylo、Lean 4、Roc、Swift、Koka |
| **128-bit SIMD 与位掩码探测** | 原生 `REG_CLASS_VEC` + `intrin.v128_cmpeq_mask16`（5 指令无分支 NEON `UMAXV` / x86 `PMOVMSKB`）与硬件 AES/SHA256/CRC32C | Ring 1 Core | 数据处理、密码学、运行时 |
| **全平台（含 ESP32 / Win ARM64）** | `.ktpk v4` 目标包 × `.kplat` 符号桩 + `kova-builtins.kbc` | Ring 1 + `.ktpk` | 桌面、服务端与嵌入式生态 |
| **单源 GPU 与 Wasm** | Ring-2 `mod_simt`（WGSL / Metal MSL / 二进制 SPIR-V 1.3 / CUDA PTX）与 `mod_wasm` | Ring 2 | Slang、Rust-GPU、AI DSL |
| **精化类型 / 线性类型 / `ghost`** | **严格留在 Ring 3（前端）**，仅向 Kova 传递擦除后的干净 KIR 与形式化事实（`assume`/`nsw`/`noalias`） | Ring 3 | Lean 4、Verus、Austral |

> **双前端防腐门禁**：Kova CI 长期并行验证 **Taut 前端** 与独立非 Taut **Tiny-C 前端**（`examples/tiny_c_frontend/tinyc_kova.py`，`2.24 ms` 直出原生可执行）及 C/Rust/Python `libkova` 宿主，从机制上杜绝 Taut-isms 侵入。

---

## 二、Taut 形式化能力对 Kova 的五大实测红利

1. **零开销内存安全的平坦 Arena 索引**：通过 Taut L0 `FarkasUnsat` 自动消除 `insts[id]`/`blocks[b]` 等热循环边界检查（`main.taut` 单次构建消除 **2,913 处**边界检查与 **7,084 处**溢出检查，保持 100% 内存安全与 `live=0`）。
2. **用 `linear record` 把管线不变量变成编译期类型错误**：`UnsealedBlockToken -> seal()`、`UnsignedMachoExe -> sign()`、`UnsealedDwarfLineTable`、`UnsealedStackMap` 与 `RuleCertBuilder` 全部由线性类型强制闭合，漏封口/漏签名直接拒绝编译。
3. **100% L0Fast 位域无重叠 + 1,744 条 Lean 4 独立机检**：全 5 架构 `pack_bits[UInt32/UInt16]` 指令编码器 100% 经 Taut `BvBoundsUnsat` 证明零位域重叠，并经独立 Lean 4 内核机检 **`1,744 / 1,744` 定理（`0 sorry`）**。
4. **D-26 纯目录包 + D-27 元编程消除样板代码**：全仓 31 个 Go 风格目录包零环依赖；`@derive(FromRepr, Name) @ffi.repr(UInt8)`、`quote match_arms` 与 `comptime` 表生成器让新增指令集扩展只需声明数据表，彻底避免 LLVM 式数万行手写后端膨胀。
5. **端到端最小可信链闭环**：
   ```text
   Taut 源码 --(20,337 L0/L1 证明 + Lean 4)--> Taut MIR --(KIR Translation Validator)--> Kova KIR
     --(15/15 QF_BV + Z3 + Post-RA 符号校验 + 1,744 Lean 4 编码定理 + kova-link)--> 原生机器码
   ```

---

## 三、纯 Taut 自举实测成绩（`kova 1.3.4`）

- **100% 纯 Taut、零 C 胶水**：包括跨 OS 命令行参数与权限（[cli_os.taut](../cli_os.taut)）及 macOS/Linux/Windows 可执行内存管理（[backend/pipeline/jit_pal.taut](../backend/pipeline/jit_pal.taut)）在内的全部代码均为纯 Taut `@target(os/arch)` 实现。
- **进程内零子进程嵌入式集成**：`libkova.a`（`--lib static --no-runtime`）直接静态合入 `taut` 编译器进程，`libkova.dylib/.so/kova.dll` 严格导出 12 个 `kova_*` C-ABI 符号且 **0 个 `_taut_*` 泄漏**。
- **Stage-0（LLVM）== Stage-1（Kova）比特级不动点**：
  - 使用 `taut build main.taut --backend kova --opt O3` 自举编译 Kova 全部 `1,427` 个函数（`12.40 MB` KIR），产物仅 **`1.71 MB`**（比 LLVM `-O2` 的 `3.80 MB` **小 2.22×**）；
  - Stage-1 运行 `fuzz-opt 100`（`15.6 ms`）与 `tck 30`（`27.8 ms`）分别**快于 LLVM Stage-0 24% 与 2.0×**；
  - Stage-0 与 Stage-1 在全 5 项基准的 `__TEXT,__text` 段、`-j1` vs `-j8` 并行编译及动态 `.ktpk` 加载上达成 **100% SHA-256 比特一致**。
