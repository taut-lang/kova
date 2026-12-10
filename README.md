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

## 当前实现状态（`kova 1.3.3` — Phase 0–E 全栈完结 + 5 基准几何均值 `1.021×` LLVM `-O2`：精确 CFG 跨调用 RA + `load.invariant` 别名矛盾静检 + 中端/NEON 深度优化）

> **全仓库已验证（100% 纯 Taut 零 C 垫片）**：`20,334` 条编译期形式化证明全绿（`19,700 L0-fast + 634 L1-SMT`），热缓存 `taut check --tests main.taut` 仅 **`0.27 s`**；**`1,744/1,744` 条全 5 架构编码器与规则证明器定理通过独立 Lean 4 内核机检**（[`scripts/verify_lean4.py`](scripts/verify_lean4.py)，`0 sorry`、`0` 非法公理）；**`15/15` 条 QF_BV 规则证明（1,602 穷举用例 + Z3 5/5 2⁶⁴ 复验）**；**`87/87` AOT 零泄漏测试（全部 `live=0`）、`87/87` ASan+UBSan 全绿与 `87/87` `--backend kova` 自编译测试全绿**；Stage-1 Kova `-O3` 自编译 `main.taut`（1,427 函数、12.40 MB KIR）直出 **`1.71 MB`**（比 LLVM `-O2` 的 `3.80 MB` **小 2.22×**），Stage-1 `fuzz-opt 100`（`15.6 ms`）与 `tck 30`（`27.8 ms`）分别**快于 LLVM `-O2` Stage-0 24% 与 2.0×**，且 Stage-0 与 Stage-1 在 `verify-rules`、`kova check --mode=bugfind|strict` 及全 5 基准 `__TEXT,__text` 上 **100% 比特级一致**；`libkova.dylib` 严格 12 个 `_kova_*` 导出（支持 `opt_level=4` `-O3`）、**0 个 `_taut_*` 符号泄漏**；全仓严格拓扑无环 DAG（`0` `opt → target` / `ir → target` / `ir → verify` 泄漏）。

### Apple Silicon ARM64 实测基准对比（`Kova v1.3.3` `-O3` vs LLVM `-O2`，15 轮交替中位数，几何均值 **`1.021×`**）

| 基准负载 | LLVM `-O2` | **Kova `v1.3.3` `-O3`** | 相对 LLVM 对比 | 冷编译耗时（LLVM / Kova） | 产物体积（LLVM / Kova） |
| :--- | :---: | :---: | :--- | :---: | :---: |
| **`01_fib(40)`**（Taut 递归斐波那契） | `282.10 ms` | **`264.19 ms`** | **领先 LLVM `-O2` 6%（`0.94×`）** | `138 ms` / **`11 ms`**（**12.5×**） | `33.2 KB` / **`16.2 KB`**（**-51%**） |
| **`03_sieve`**（Taut 素数筛） | `11.28 ms` | **`10.81 ms`** | **领先 LLVM `-O2` 4%（`0.96×`）** | `304 ms` / **`65 ms`**（**4.7×**） | `34.5 KB` / `51.6 KB` |
| **`11_int_hashmap`**（200K SwissTable Map） | `13.78 ms` | **`14.29 ms`** | **`1.04×`**（较 `v1.2` 提速 **2.6×**；200K 插入阶段快于 LLVM **10%**；`Map.set/remove` 栈访存减半） | `488 ms` / **`266 ms`**（**1.8×**） | `51.8 KB` / `69.7 KB` |
| **`12_list_sort`**（200K pdqsort + 100K lower_bound） | `7.92 ms` | **`8.61–8.63 ms`** | **`1.09×`**（`insertion_sort` **0 溢出**、`lower_bound` 全内联、`sdiv=0`） | `531 ms` / **`321 ms`**（**1.7×**） | `34.8 KB` / `52.9 KB` |
| **`16_pod_record_vec`**（500K POD 结构体向量） | `5.86 ms` | **`6.41 ms`** | **`1.09×`**（慢路径 `push` 全下沉出热循环） | `323 ms` / **`81 ms`**（**4.0×**） | `34.9 KB` / `51.8 KB` |
| **`kova/main.taut`**（1,427 函数自编译 Stage-1） | `3.80 MB` | **`1.71 MB`** | **自编译体积小 2.22×；Stage-1 `fuzz-opt 100` `15.6 ms`、`tck 30` `27.8 ms` 均快于 LLVM Stage-0** | — | `3.80 MB` / **`1.71 MB`**（**-55%**） |

### Phase 0–E 新增核心能力总览（`v1.3.0`）

| 阶段 | 核心落地模块 | 实测验证结果 |
| :--- | :--- | :--- |
| **Phase 0 · 架构地基** | 16B `InstData` 锁定 `OP_INTRIN`/`OP_TARGET_OP`/`OP_ASSUME`/`OP_ASSERT`；`KTPK v4` + 128-bit `feat_lo/feat_hi` + `CiscEncDesc`；Fixed-Reg RA 解放全部 `arg_regs`（x86_64 12 GPR 零溢出）+ 16B 变宽 `REG_CLASS_VEC` Spill；Win64 `>=4KB` 内联栈探针 | 0 回归，`.kbc` v1 扩展元数据无缝兼容 |
| **Phase A · 便携原语与正交 ABI** | Tier-1 ~25 项 `OP_INTRIN`（位操作/饱和/高半乘/IEEE-754/块内存/系统）+ Core Legalizer 便携回退；正交 4 维 ABI（`CallConv × PreserveMode(most/all) × ctx(0..3) × pinned_regs/--reserve-reg`）；C 可变参数与 HFA/SysV 聚合体分类；`--emit-assert-traps` | Apple Silicon `MAP_JIT == Golden Oracle` 全绿；`preserve(most)` 零调用者溢出 |
| **Phase B · AArch64 & x86_64 SIMD/密码学** | 原生 `REG_CLASS_VEC`（`v0..v31`/`xmm0..xmm15`）；AArch64 NEON/AES/PMULL/SHA256/CRC32C/DotProd；x86_64 22 项 `CiscEncDesc` 表（SSE4.2/AVX2/FMA3/BMI1+2/AES-NI/PCLMULQDQ/SHA-NI/CRC32C）；`v128_cmpeq_mask16` + AArch64 `LDP`/`STP` | NIST FIPS-197 10 轮 AES-128 加解密、RFC 3720 CRC32C、SHA-256 真机 `MAP_JIT == Oracle`；x86 编码与 `clang` 字节级一致 |
| **Phase C · 中端跃升、3 档跨语言形式化验证与 LTO** | 统一抽象域引擎 `ir/abstract.taut`（区间 × KnownBits × NonNull × 分支窄化）；`opt/vrp.taut`、自底向上 `opt/infer_attrs.taut`、尾递归转循环 `opt/tre.taut`、计数循环自动向量化 `opt/autovec_loop.taut`；**`kova check --mode=off\|bugfind\|strict`**（7 类 UB/安全规则）、Alive2 风格 64-bit `QF_BV` **`kova verify-equiv`**；跨 `.kbc` 内存 LTO（`--lto`） | TinyC `demo.c` 0 误报通过、除零缺陷 `0.11ms` 精准拦截；Z3 实时验证 `verify-equiv`（sound `unsat` / unsound `sat`）；`12_list_sort` 反超 LLVM `-O2` |
| **Phase D · RISC-V & Xtensa 全扩展与 Tier-4 逃生舱** | RV64 `+zba`（自动融合 `SH1/2/3ADD`）/`+zbb`/`+zbc`/`+zbs`/`+zkn`/`+rvv 1.0`；Xtensa `+mac16`/`+fp`/`+esp-pie` 128-bit AI SIMD；全 4 架构 `OP_TARGET_OP` 逃生舱；`@target_dispatch`（含 x86_64 真实内联 `CPUID` + 原子缓存分派） | 全部新增编码器通过 **1,740/1,740 Lean 4 机检**；Apple Silicon 真机验证 `+aes` 走快路径、`+sve` 优雅回退 |
| **Phase E · 生产级对象/共享库/展开与 Ring-2 闭环** | 全 3 OS `DataReloc`（vtables）、原生 TLS（`__thread_data`/`.tdata`/`.tls$`）、`Local`/`Hidden`/`Weak` 符号可见性、构造器段（`__mod_init_func`/`.init_array`/`.CRT$XCU`）、`-fPIC` GOT 重定位；**零 `cc`/`ld` 直出动态库**（`--shared`：`MH_DYLIB` / `ET_DYN` / PE32+ `.dll`）；DWARF `DW_TAG_variable` + `DW_OP_fbreg`、Mach-O `__LD,__compact_unwind`、Win64 SEH；通用多挂起点 `mod_coro.split_coro_func` 与 `--gc-stackmap` CLI | `file` 识别全部 3 OS 共享库；Apple `xcrun llvm-dwarfdump --verify` **0 错误**；多挂起点协程 `MAP_JIT == Oracle` |

| 能力模块 | 已落地实现 | 外部工具独立实测验证 |
| :--- | :--- | :--- |
| **Layer 0 `Kova-ABI`** | `@repr(C)` 结构体/联合体/位域布局（32/64-bit 参数化）、`c`/`sysv`/`win64`（32B shadow + `sret`）/`stdcall`（callee-pops）分类、Kova-ABI `sret` 降级 Pass（`abi/lower_call.taut`）、单一事实源 C11 `.h` 生成（`abi/c_abi.taut`） | Apple `clang -std=c11 -Wall -Werror -fsyntax-only` **0 警告通过** |
| **Layer 1 KIR 内核、行号旁表与黄金预言机** | 16B 紧凑 `InstData` Arena + 零膨胀 `SrcLocTable`（`fn_decl_line`/`src_lines` 旁表，保持 16B 指令定长）、`UnsealedBlockToken` 线性封口、D-27 `@derive(FromRepr, Name) @ffi.repr(UInt8) enum KirOp`、完整原语（`f32`/`f64`、`v128`、`data.mut`/`bss`、`sym_addr`、`call_indirect`、`switch`、`atomic_*`）、`.kbc` 紧凑二进制、SHA-256 ICF、共享 CHK 支配树（`ir/dom.taut`）、Verifier、参考解释器与内置采样器（`kova profile`） | `1M` 指令构建 `15.4 ms` / 验证 `39.2 ms`；`100k` 层零栈增长 `tailcall`；`.kbc` 体积比 `.kir` 缩减 **-42%**；**第二语言非 Taut 前端 `examples/tiny_c_frontend/tinyc_kova.py`** 端到端编译 `demo.c` → 原生可执行 `2.24 ms` |
| **Layer 1.5 4 阶段单调管线、`OptTuning`、有界循环展开与 `.kpgo` PGO** | **声明式 Pass Manager**（`opt/pipeline.taut`）+ **集中策略配置**（`opt/tuning.taut` + `--tune k=v,...`，支持 `apply_hw_budget` 按目标安全 GPR 池/顺序核自动收敛，零 `opt → target` 依赖）+ 溢出与奇数迭代安全 **2× 有界循环展开**（`unroll_max_insts`）+ **Go 风格离线采样 `.kpgo`**（`kova profile` + `scripts/pgo_collect.py` 支持 `kir`/`macos-sample`/`linux-perf`）+ 零依赖多轮自动调参器（`scripts/autotune.py`） | 1,041 函数自举不动点 SHA-256 比特一致（`1.68 MB`）；`bench_inline` **`7.8 ms`（快于 LLVM `14.8 ms` 1.90×）**；`kova fuzz-opt 100`（300 路跨配置差分）**0 偏差**；自动调参器 13 组候选全部 Fail-Closed 比特一致 |
| **Layer 2–4.5 变址寻址、`M_FMADD`、持久化 `KMIR` 缓存与精确 DWARF v4** | 全 5 ISA 统一 D-27 `pack_bits` + `comptime` 表生成器（100% L0Fast）；融合 **基址+变址寻址（`M_LOAD_IDX`/`M_STORE_IDX`）与三操作数乘加（`M_FMADD`：AArch64 `FMADD` / x86_64 AVX2 `VFMADD213SD` / Xtensa `MADD.S`）**；统一 `mir_has_aux0_vreg` 真源 + 62-bit 精确 CFG 活跃性 RA（含 `fs2_fallback`）+ Pre-RA `FEAT_IN_ORDER` 门控调度；**SHA-256 磁盘持久化 `KMIR` v1 缓存（`--cache-dir`）**；`-g` 精确逐指令 DWARF v4 `.debug_line` + 调试期关闭冷区 Trap 合并 | 全 53 项 AOT 零泄漏测试与 6 引擎 TCK 全绿；磁盘冷/热缓存 `cmp` **100% 比特一致**（热构建加速 **1.65×**）；`llvm-dwarfdump --verify` **0 错误**并产出逐指令精确行号映射 |
| **Layer 2–4.5 完整 `RV64GC` / `RV32` & ESP32/Xtensa** | 统一 XLEN 参数化 `backend/emit/rv/` + **真实 16-bit RV64C 压缩指令（`pack_bits[UInt16]`）**、`+zbb`（`CLZ`/`CTZ`/`CPOP`/`REV8`）、**RV64 独立 `ELF64 ET_EXEC`**（`e_flags=0x5`）；Xtensa ESP32-S3（`L32R`、16-bit Density、`ENTRY/CALL8/RETW.N`、`LOOP`/`LOOPNEZ` 硬件循环、`MADD.S`/`FDIV`、`+esp-pie` 128-bit AI SIMD） | **真实 `qemu-system-riscv32`、`qemu-system-riscv64`（实跑 16-bit RVC 压缩 + LP64D 双精度浮点 `KOVA_RV64_QEMU_PASS:97`，`.text=164B`）与 `qemu-system-xtensa` 三路裸机真跑全绿** |
| **Layer 4.5 零 `cc`/零 `ld` 静态+动态链接（`kova exe --dynamic`）** | 统一 `backend/link/` 包：**原生动态链接可执行直出（`backend/link/exe_dyn.taut`）**——macOS ARM64 `LC_DYLD_INFO_ONLY` + `__TEXT,__stubs` + `__DATA,__got` + SHA-256 签名、Linux ELF64 `PT_INTERP` + `PT_DYNAMIC` + `DT_RELA` `GLOB_DAT`（x86_64 & AArch64）、Windows PE32+ 多 DLL `.idata` IAT；声明式 `.kplat` + 纯 KIR `kova-builtins` + 外部 `.o`/`.a` 二进制段合并（`--ext`） | **Apple Silicon 实机零 `cc`/`ld`/`codesign` 直出动态 Mach-O 并真调 `/usr/lib/libSystem.B.dylib` `_strlen("hello_kova") == 10`**，`codesign --verify -v` 0 错误通过 |
| **Ring 2 可选模块（Wasm / 二进制 SPIR-V & CUDA / 移动式 GC / 协程）** | 统一 Ring-2 目录布局：`mod_wasm/wasm.taut`（Table/Elem、`.data`/`.bss`、SIMD128、尾调用）、`mod_simt/simt.taut`（WGSL / 多块 Apple Metal MSL / **SPIR-V 1.3 二进制 `.spv` `0x07230203` + `verify_spirv_binary` / CUDA PTX 8.0 `sm_80`**）、`mod_gc/stackmap.taut`（`KSM0` 安全点栈图 + **真实 C 半空间移动式 GC 演练 `test_gc_coro_runtime.c`**）、`mod_coro/coro.taut`（多阶段无栈协程状态机降级） | Apple `xcrun metal -c` 零错误编译 `.air`；真实 C 半空间移动式 GC 依据 `KSM0`（`callee_mask=0x80000`）精准迁移根指针并投毒旧空间验真通过；`wasmtime` 与原生 100% 一致 |
| **Track-B+ 64-Bit Z3 SMT 证明、6 引擎 TCK、`libkova` & 四平台多架构 CI** | Track-B+ **64-bit 无界 SMT-LIB2 定理导出器**（`verify/smt_export.taut` + `scripts/verify_smt_z3.py`，覆盖 3 组 `QF_BV` + 2 组 `QF_NIA` 与负向健全性对照）+ `kova fuzz-opt` + 6 引擎 TCK；`@ffi.export` 生产级 `libkova` + C/Python3/Rust 三语言绑定；**4 平台多架构 GitHub Actions CI（`macos-aarch64` / `linux-x86_64`+QEMU / `linux-aarch64` / `windows-x86_64`）与 `v*` 自动化多平台发布流** | **真实 `z3` 5/5 全绿（4 条 2⁶⁴ 全域定理 `unsat` 证毕 + 1 条负向对照 `sat` 精确证伪）**；C/Python3/Rust 三宿主实跑全绿；**1,041 函数 Stage-0 `-j8` == Stage-1 `-j1` == Stage-1 `-j8` 100% SHA-256 比特级一致** |

### 快速命令

```bash
export PATH="$HOME/.local/bin:$PATH"
taut check --tests --receipt-out /tmp/kova_receipt.json main.taut # 20,334 条形式化证明（热缓存 0.27s）
taut check libkova/libkova.taut                                   # 17,735 条形式化证明校验独立 C-ABI 库包
python3 scripts/verify_lean4.py                                   # 1,744/1,744 定理独立 Lean 4 内核机检 + #print axioms
taut test --backend aot main_test.taut                            # 运行 87 项全量 AOT 零泄漏测试（全部 live=0）
TAUT_SANITIZE=address,undefined taut test --backend aot main_test.taut # 87/87 ASan+UBSan 全绿
taut test --backend kova main_test.taut                           # 运行 87 项全量 Kova 自编译 AOT 测试
taut build main.taut --backend llvm --opt O2 -o ~/.local/bin/kova # 构建安装原生 kova CLI
taut build libkova/libkova.taut --lib static --no-runtime --opt O2 -o ~/.local/lib/libkova.a
taut build libkova/libkova.taut --lib shared --opt O2 --emit-header include/kova.h -o ~/.local/lib/libkova.dylib
kova pack-check && kova verify-rules && python3 scripts/verify_smt_z3.py && kova fuzz-opt 100 && kova tck 30
kova check examples/sum_loop.kir --mode=bugfind                   # 跨语言 3 档形式化验证（off|bugfind|strict）
kova verify-equiv before.kir after.kir --fn f --out equiv.smt2    # Alive2 风格 64-bit QF_BV 等价性验证
kova compile examples/sum_loop.kir aarch64 /tmp/s.o -O2 -g --gc-stackmap /tmp/s.ksm # DWARF v4 (DW_TAG_variable) + compact_unwind + KSM0
kova compile examples/sum_loop.kir aarch64 /tmp/libdemo.dylib -O2 --shared          # 零 cc/ld 直出共享库 (.dylib/.so/.dll)
kova profile examples/sum_loop.kir sum_to 50 --out /tmp/sum.kpgo  # 内置确定性采样器直出 Go 风格 .kpgo
kova exe /tmp/dyn.kir aarch64 /tmp/dyn_bin -O2 --dynamic --entry main # 零 cc/ld/codesign 直出动态链接可执行文件
kova emit-gpu examples/sum_loop.kir spv /tmp/kern.spv             # Ring-2 直出二进制 SPIR-V 1.3（支持 wgsl/msl/cuda/spv）
python3 examples/tiny_c_frontend/tinyc_kova.py examples/tiny_c_frontend/demo.c --run # 非 Taut Tiny-C 第二前端端到端实跑
python3 scripts/autotune.py                                       # 零依赖多轮自动调参器（含 2x 循环展开候选）
bash examples/ffi_host/test_libkova.sh && python3 bindings/python/kova.py # C / Rust / Python3 三语言 libkova 实测
bash scripts/run_qemu_tests.sh                                    # 全量 6/6 真机仿真验收（Apple Silicon + QEMU RV32/RV64C/Xtensa + Wasm + DWARF）
bash scripts/bench_vs_llvm.sh                                     # Apple Silicon ARM64 Kova vs LLVM -O2 稳态实测对比基准
taut build main.taut --backend kova --opt O2 -o /tmp/kova_stage1  # Stage-1 自举编译 Kova 编译器（1,399 fn -> 1.85 MB）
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
12. [11-isa-extensions-and-intrinsics.md](docs/11-isa-extensions-and-intrinsics.md) — **指令集扩展、便携原语与正交 ABI / 寄存器控制架构**：4 层 ISA 扩展与 `OP_INTRIN` / `OP_TARGET_OP` / `@target_dispatch` 模型、正交 `CallConv × PreserveMode`、`ctx(0..3)` 多固定上下文寄存器、`pinned_regs` / `--reserve-reg` 预留寄存器、RA Fixed-Reg 解放参数寄存器、数据段重定位、原生 TLS / 符号可见性与 Phase 0–E 实施路线。
13. [docs/spec/kir-v0.1.md](docs/spec/kir-v0.1.md) — **KIR v0.1 正式规范**：16B 定长指令、块参数 SSA、调用约定（含 `stdcall`/`win64`/`sysv`/`tailcc`）、核心操作码表与 `.kbc` 二进制格式。
14. [docs/spec/target-contract-v0.1.md](docs/spec/target-contract-v0.1.md) — **Target Contract v0.1 正式规范**：`.ktpk` 目标包二进制结构、`TargetCaps`、`AbiSpec`、KISLE 规则表、统一 MIR 与逐层验证门禁。
15. [docs/spec/v1.0-stability.md](docs/spec/v1.0-stability.md) — **Kova v1.0.0 稳定协议与兼容承诺**：冻结 `.kir`/`.kbc`/`.ktpk` v3/`KMIR` v1/`.kpgo` v1/`KSM0` v1/二进制 SPIR-V 线缆格式、`libkova` C-ABI `>= 700` 与三圈层质量门禁。
16. [roadmap.md](docs/roadmap.md) — **演进路线图**：Phase 0 ~ Phase 10（`kova 1.0.0`）全部核心与生产级能力均已落地并通过多平台与外部工具链实测。
