# Kova 演进路线图（Roadmap）

> **当前发布版本**：**`kova 1.3.4`**（5 平台原生 CI + PR 必跑 5 平台 Release 校验 + GitHub Pages 官网已上线）
> **工程策略**：始终坚持**“尽早端到端闭环 + 尽早异构压测 + 逐层形式化守卫”**，拒绝只写文档或只做单架构原型。

---

## 里程碑总览（Phase 0 ~ Phase 11，全部完成 ✅）

| 阶段 | 版本 | 核心交付与实测验收 |
| :--- | :---: | :--- |
| **Phase 0 – 0.5** | `spike` | 完成 00–08 核心架构设计与 ADR 定型；4/4 Taut 宿主探针真机全绿（16B 平坦 `List[InstData]` 1.05ms/1M、8 核 8.3× 扩展、0 泄漏 `libkova`、14.6µs `MAP_JIT`），详见 [09-phase0.5-spike-report.md](09-phase0.5-spike-report.md) |
| **Phase 1** | `0.4` | 冻结 [KIR v0.1](spec/kir-v0.1.md)；落地 16B Flat Arena、线性封口门禁、`.kir`/`.kbc` 编解码、SHA-256 ICF、CHK 支配树 Verifier 与 Golden Oracle 解释器（10 万层零栈增长 `tailcall`） |
| **Phase 2** | `0.5` | 冻结 [Target Contract](spec/target-contract-v0.1.md)；落地单管线后端骨架（Core Legalizer → KISLE ISel → RA + Post-RA 校验器 → AArch64 发射器 → 原生 Mach-O `.o` + `verify-jit`） |
| **Phase 3** | `0.5` | **异构极限压测**：零改核心代码落地可组合 `.ktpk` Overlay 引擎、`riscv32i+m` 与 `xtensa-esp32s3`（窗口 ABI + 16-bit Density + 后向 `L32R` 字面量池）、ELF32/64 写入器、位级 ISA 模拟器与 `hooks.wasm` |
| **Phase 4** | `0.5` | 落地 Tier-2 `aegraph` 优化器、`mem2reg`/LICM、Layer 0 `Kova-ABI`（C11 `.h` 通过 `clang -Wall -Werror`）、Ring-2 Wasm32 发射器、`libkova` C-ABI 动态/静态库、多线程并行缓存与 5 引擎 `kova tck` |
| **Phase 5** | `0.6.0` | 落地 `x86_64`（SysV & Win64 PE-COFF）构成 4-ISA × 3-OS 矩阵；落地零 `cc`/`ld`/`codesign` 独立可执行直出（`kova exe`）、`f32/f64`/`v128`、Track-B 规则证明器、Ring-2 `mod_simt`/`mod_gc` 与 DWARF v4 |
| **Phase 6** | `0.7.0` | 补齐 `call_indirect`/`switch`/`data.mut`/`bss`/`atomic_*`、纯函数内联器、完整 DWARF v4（`llvm-dwarfdump --verify` 0 错）、Unix `ar` 归档检视、`libkova` ABI v700 与 6/6 真机/QEMU 回归套件 |
| **Phase 7 – 7.5** | `0.8.0–0.8.2` | 重构严格无环 DAG 与 Taut D-26 纯目录包（31 包零环）；落地多类 `FPR` 银行、多块内联、Win64 SEH、统一 XLEN `RV32/RV64GC`、外部 `.o`/`.a` 二进制段合并、`.kbc` 进程内 FFI，并达成 **Stage-0 == Stage-1 比特级自举不动点** |
| **Phase 8** | `0.9.0` | 升级 D-27 元编程底座（`@derive(FromRepr, Name)` + `pack_bits` + `comptime` 表生成）；落地 `M_CMP_BR`/`M_MADD`、AArch64 `+lse`、x86_64 `+bmi1`/`+avx2`、16-bit RV64C + `+zbb`、Xtensa 硬件循环 + `+esp-pie`、`.kplat`/`kova-builtins`、动态 `--target-pack` 与 C/Python/Rust 三语言绑定 |
| **Phase 9** | `0.10–0.11` | 建立 **4 阶段单调 Pass Manager**、集中 `OptTuning` + 硬件预算收敛、自然循环分析、通用 LICM/`mem_opt`/If-Conversion/循环旋转/IV-LSR、4 通道 SLP 自动向量化、Go 风格 `.kpgo` PGO 与 `kova_scripts autotune` |
| **Phase 10** | `1.0.0` | 落地 `M_LOAD_IDX`/`M_FMADD`、2× 有界循环展开、持久化 `KMIR` v1 磁盘缓存、**零 `cc`/`ld` 跨平台动态可执行直出（`--dynamic`）**、Track-B+ 64-bit Z3 证明、二进制 SPIR-V 1.3 + CUDA PTX 8.0、真实 C 移动式 GC 演练、**非 Taut Tiny-C 第二前端**与 [v1.0 稳定协议](spec/v1.0-stability.md) |
| **Phase 11** | **`1.1–1.3.4`** | **全栈指令集扩展、形式化验证、LLVM 级性能打平与全平台工程交付**（详见下方分解） |

---

## Phase 11 详述（`kova 1.1` → `1.3.4`，已完成 ✅）

### 1. Phase 0–E 全栈能力闭环（`v1.3.0`）
- **架构地基与便携原语**：16B `InstData` 锁定 `OP_INTRIN` / `OP_TARGET_OP` / `OP_ASSUME` / `OP_ASSERT`；`.ktpk v4` 升级 128-bit `feat_lo/feat_hi` + `CiscEncDesc`；落地 Tier-1 ~25 项便携原语 + Core Legalizer 回退、**正交 4 维 ABI（`CallConv × PreserveMode(most/all) × ctx(0..3) × pinned_regs`）**、C 可变参数与 HFA/SysV 聚合分类。
- **现代 SIMD / 密码学与全架构扩展**：原生 `REG_CLASS_VEC`（`v0..v31`/`xmm0..xmm15`）；AArch64 NEON/AES/PMULL/SHA256/CRC32C/DotProd + `LDP`/`STP`；x86_64 22 项 `CiscEncDesc`（SSE4.2/AVX2/FMA3/BMI2/AES-NI/PCLMULQDQ/SHA-NI/CRC32C）；RV64 `+zba`/`+zbb`/`+zbc`/`+zbs`/`+zkn`/`+rvv 1.0`；Xtensa `+mac16`/`+fp`/`+esp-pie`；全 4 架构 `OP_TARGET_OP` 与 `@target_dispatch`（含 x86_64 内联 `CPUID`）。
- **跨语言 3 档形式化验证与 LTO**：共享抽象域引擎 `ir/abstract.taut` 同时驱动 VRP 优化与 **`kova check --mode=off|bugfind|strict`**（7 类 UB 审计）；落地 Alive2 风格 64-bit `QF_BV` **`kova verify-equiv`**、跨 `.kbc` 内存 LTO（`--lto`）、TRE 尾递归转循环与计数循环自动向量化。
- **生产级链接、调试与 Ring-2 闭环**：全 3 OS `DataReloc`（vtable）、原生 TLS、符号可见性、构造器段、**零 `cc`/`ld` 共享库直出（`--shared`：`.dylib`/`.so`/`.dll`）**、DWARF `DW_TAG_variable` + `DW_OP_fbreg`、Mach-O `__compact_unwind`、Win64 SEH、多方言零外链验证汇编器 `mod_asm`（GAS/Intel/NASM/Plan 9）与 `--gc-stackmap`。

### 2. 中端/RA/NEON 深度性能优化与形式化加固（`v1.3.1 – v1.3.3`）
- **Class 6c `load.invariant` 别名矛盾静检**：在 `verify/checker.taut` 中捕获写别名冲突，彻底杜绝前端错误标注导致的静默误优化。
- **精确 CFG 跨调用 RA 与冷热分离**：落地精确跨调用活跃性 `vreg_live_after_pos_in_blk`、CFG 生命周期空洞借用 `find_lifetime_hole_reg`、叶子窄常量重物质化、以及 Post-RA 冷块慢路径/Trap 下沉。
- **中端代数与 NEON 微架构精调**：精确模线性缩放地址重结合（`ptr_add + shl(add/sub)`）、精确 2 次幂 `sdiv`/`udiv`/`urem` 强度削减、多块 `OP_TAILCALL` 内联、AArch64 立即数 `M_ICMP_SET`、Lean-4 认证 `enc_umaxv_16b` 与 5 指令无分支零值快拒 `v128_cmpeq_mask16`。
- **实测成绩**：Apple Silicon 5 项核心基准 15 轮中位数几何均值达 LLVM `-O2` 的 **`1.021×`**（`01_fib` 快 6%、`03_sieve` 快 4%、冷编译快 **`1.7×–12.5×`**），Stage-1 自编译仅 **`1.71 MB`**（比 LLVM 小 **2.22×**），`1,744 / 1,744` Lean 4 机检定理（`0 sorry`）、`20,337` Taut 证明、`87/87` AOT + ASan/UBSan + `--backend kova` 全绿。

### 3. 全平台交付、PR 门禁与文档官网（`v1.3.4`）
- **5 平台全架构 CI + PR 必跑完整 Release 校验**：新增原生 `windows-11-arm`（PE `0xAA64` + 原生 AArch64 `MAP_JIT`），macOS 升级为 **Universal Binary（`arm64 + x86_64` 胖二进制 `kova` / `libkova.dylib` / `libkova.a`）**，所有 Release 附带自动校验的 `SHA256SUMS.txt`；PR 与 `main` 自动执行完整 5 平台构包与 `verify-archives` 归档内容核验。
- **32 位 x86 PAL 预备**：`cli_os.taut` 与 `jit_pal.taut` 已完成 32 位指针宽度与 `@target(arch = "x86")` 适配，8 个桌面目标 `taut check` 全部 0 错误通过。
- **面向用户的 `README.md` 与 GitHub Pages 官网**：发布与 Taut 同风格的 5 页双语官网（https://taut-lang.github.io/kova/）并全量对齐 `docs/` 规范与设计文档。

### 4. LLVM 对齐深度能力升级（Stage 1 – 7，已完成 ✅）
- **架构统一与二进制对象/运行时 Lean 4 证明**：`.ktpk v4` 统一内置 `os_abi`/`obj_format`（彻底清零核心层 `p.name ==` 分发），新增 0-import 独立证明包 `backend/obj/proofs/obj_proofs.taut`（39 条 Lean 4 定理覆盖 ELF/Mach-O/COFF/DWARF CFI/WinARM64 SEH）与 `backend/runtime/proofs/rt_proofs.taut`（35 条 Lean 4 定理覆盖 `bf16`/`f16` RNE 互逆与 `i128` 进位/借位健全性），总计 **2,151 条 Lean 4 定理（0 sorry）** 与 **22,735 条 Taut 编译期证明**。
- **代码生成与通用优化升级**：落地 Exact-CFG Greedy Spill Rescue + Post-RA 冗余重载 CSE（`regalloc_split.taut`）、Load/FP-Intrinsic 关键路径调度（`sched.taut`）、小常数循环全展开与 `memset`/`memcpy` 惯用法识别（`opt/loop_unroll.taut`），以及带预头行基址外提与运行时无别名版本化的通用多加载/2D 模板 `v128` 自动向量化（`opt/autovec_general.taut`，Apple Silicon `poly_jacobi2d` 提速 **1.81×**，`clbg_spectral` 达 **`0.95×`** 反超 Clang `-O2`）。
- **调试/展开/插桩/ThinLTO/嵌入式闭环**：升级生产级 `.eh_frame` DWARF CFI 序言展开、Windows ARM64 打包 SEH `.pdata`（通过 `llvm-dwarfdump --eh-frame` 与 `llvm-readobj --unwind` 实测）与 `DW_AT_frame_base`/`DW_OP_regN`/`DW_TAG_inlined_subroutine`；新增通用 IR 级 Sanitizer（`--sanitize=ubsan|asan|cov|all`）、ThinLTO 摘要索引跨模块导入与死函数裁剪（`backend/link/thinlto.taut`）；落地便携 `f16`/`bf16`/`i128` 原语、零 `libgcc` 裸机 `kova compiler-rt` 与 Linux CI 真实 `qemu-arm` ARM32 Thumb-2 执行验收；行业测试套扩展至 **TestFloat 265,019/265,019**（含全 65,536 `f16` + 全 65,536 `bf16` + `f32` + `f64`）与 **abi-cafe 127/127**（含 `__uint128_t` 寄存器对互操作）。

---

## 后续展望（Post-`v1.3.4`）

- **32 位 x86 宿主发行包（`i686-unknown-linux-gnu` / `i686-pc-windows-msvc`）**：Kova 侧 `@target(arch = "x86")` 已就绪，待上游 Taut 补齐 32 位 hosted 运行时 `size_t` ABI 与跨编译链接后即可接入 `release.yml` 矩阵。
- **前沿可伸缩向量与多核调优**：利用已预留的 `PRED_REG_BASE` 与 `FEAT_SVE` / `FEAT_AVX512` 能力位，渐进解锁 AArch64 SVE2 / x86_64 AVX-512 向量代码生成与更深的循环优化。
- **外部语言前端生态**：持续完善 C / Rust / Python / Zig 等多语言前端对接示例与 `.ktpk` 第三方硬件包开发指南。
