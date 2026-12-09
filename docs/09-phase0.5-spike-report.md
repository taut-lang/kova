# 09. Phase 0.5 宿主就绪度探针实测报告（Taut Host Readiness Spike）

- **测试日期**：2026-12-09
- **测试环境**：macOS `arm64`（Apple Silicon, 16 cores），`Apple clang 21.0.0`，`rustc 1.100.0`
- **Pinned Taut 版本**：`taut 0.4.0`（`/Users/lijie/source/cpunion/tenon-lang/target/release/taut`）
- **复现命令**：`bash spikes/host-readiness/run_all.sh`

---

## 一、总结论：4/4 全绿，正式敲定「纯 Taut + 极薄系统 C Shim」作为 Kova 实现语言！

四项底盘关键风险探针全部一次性在真机实测通过，实测数据不仅达到预期，而且在**平坦 SoA 吞吐、多核线性扩展、L0 零标注边界消除、静态库体量与 Apple Silicon `MAP_JIT` 延迟**上全部达到工业级一流水平；同时探针精准暴露了 **2 条极具价值的底层工程注意事项**，提前帮 Phase 1 避开弯路。

| 探针 | 代码路径 | 核心实测结果 | 状态 |
| :--- | :--- | :--- | :--- |
| **Spike 1：1M 平坦 Arena + L0 证明 + 线性门禁** | `spikes/host-readiness/spike1_flat_arena.taut` | Pure SoA (`4×List[Int32]`, 16B/inst)：构建 **4.8 ms / 1M insts**（~208M/s），SSA 验证 **0.84 ms / 1M insts**（~1.2B/s）；热循环 **100% 边界检查 L0 消除**；`UnsealedBlock -> SealedBlock` 线性门禁零开销通过；**3 轮 3,000 指令仅 `allocs=4, live=0`**；产物体积 **35.9 KB** | **PASS** |
| **Spike 2：多线程并行编译 Arena（8M insts）** | `spikes/host-readiness/spike2_parallel_compile.taut` | 4,000 函数 × 2,000 指令 = 8,000,000 指令，共享只读 Target 表 + 线程局部可复用 SoA Arena：`1T = 38.58ms` → `2T = 19.05ms (2.02×)` → `4T = 10.22ms (3.78×)` → **`8T = 4.94ms (7.81×, 97.6% 线性效率!)`**，1/2/4/8 线程哈希 **比特级一致**，Perceus **`live=0`** | **PASS** |
| **Spike 3：C-ABI 静态库导出（C & Rust 双宿主）** | `spikes/host-readiness/spike3_cabi_export/` | `taut build --lib static --emit-header --emit-rust` 直接产出 **44 KB `libkova_probe.a`** + 标准 C99 `kova_probe.h` + 安全 `kova_probe.rs`；分别链接进独立 **C 宿主 (`cc -O2`)** 与 **Rust 宿主 (`rustc -O`)**，连续 10,000 次 FFI 调用零崩溃、零冲突、结果比特级一致 | **PASS** |
| **Spike 4：Apple Silicon `MAP_JIT` 原生机器码发射执行** | `spikes/host-readiness/spike4_map_jit/` | 纯 Taut 编写带精化类型校验（`ArmReg: 0..=31`、`imm12`/`imm16`/`imm19` 全在 L0 编译期验证）的 AArch64 编码器，经 65 行 C shim 写入 `MAP_JIT` + W^X 切换 + icache 刷新，成功执行 `add(19,23)=42` 与 100 万次循环 `sum_1_to_n(1M)=500000500000`；**发射+W^X 耗时 24.4 µs**，产物 **36.5 KB** | **PASS** |

---

## 二、通过 IR 核查挖出的 2 条黄金工程洞察（避坑清单）

跑探针的价值不仅在于看绿灯，更在于看清真实生成的 LLVM IR 与符号表：

### 洞察 1（内存布局）：Kova 核心 Arena 必须坚定采用 **Pure SoA（`List[Int32]` / `List[UInt32]` / `Bytes`）**，而非 AoS `List[Record]`
- **实测证据（核查 `/tmp/spike1_pod.ll`）**：
  - `4 × List[Int32]`（Pure SoA）：精确 **16 字节/指令**；读取直接编译为原始 `getelementptr i32` + `load i32, align 4, !tbaa`（零函数调用、零边界检查）；3 轮 3,000 次 `push` 后 `allocs = 4, live = 0`（每条指令 **0 次堆分配**）；构建速度比 AoS 快约 **1.5×–2×**。
  - `List[InstData]`（普通 POD record）：在 AOT 中存储为 `[4 x i64]`（**32 字节/指令**，2× 内存占用），且在循环内写 `insts.push(InstData { ... })` 时，当前 Taut `v0.4.0` 会为字面量临时对象触发 `taut_rc_alloc` + `taut_rc_dec`；
  - `@ffi.repr(C) record`：使用堆 `cstruct` 句柄，仅应用于真正的 C FFI 边界类型，绝不放进内部热数组。
- **架构落地约束**：Kova `FunctionArena` 的全部热数组统一用紧凑标量 SoA（`List[Int32]` / `List[UInt32]` / `Bytes`），既实现终极缓存密度（16B/inst），又零堆分配，且天然获得 Taut L0 100% 边界消除！（同时这条观察未来也可作为优化建议反哺 Taut 的 POD `List.push` 栈消除。）

### 洞察 2（双 runtime 符号隔离）：将 `libkova` 嵌入 Taut 现有 Rust 编译器（`crates/taut-kova`）时的链接方式
- **实测证据（核查 `nm -gU libkova_probe.a`）**：
  - `libkova_probe.a`（44 KB）打包了 `taut_rt_*.o`，其中导出 `taut_rc_*` 等全局符号；链接进任意 C / Rust / Zig / Go / Python 宿主完全零冲突。
  - **唯一需注意场景**：若未来在同一个 `taut-cli` 进程里**同时静态链接** `taut-rt`（Cranelift JIT 宿主 C11 runtime）与 `libkova.a`，两份 `taut_perceus_core.c` 会产生 `taut_rc_*` 重复符号。
- **零成本解法**：
  - 方案 A：在 `taut-cli` 集成阶段，通过 `taut build --lib shared` 链接 `libkova.dylib`（隐藏内部 runtime 符号，只导出 `kova_*` C ABI）；
  - 方案 B：或使用 `taut build --lib obj` 只拿 `kova.o`，与 `taut-cli` 已有的唯一一份 `taut-rt-src` 共同链接（零重复、零冗余体积）！

---

## 三、正式进入 Phase 1 的就绪确认

Phase 0.5 的全部风险假设已通过真机硬数据验证闭环：
- **宿主语言定型**：Pinned `taut 0.4.0` + 极薄跨平台系统 C shim（`MAP_JIT` / 未来可选 Wasm 宿主胶水）。
- **数据结构定型**：Pure SoA `List[Int32]` / `List[UInt32]` / `Bytes` 平坦 Arena + `linear record` 管线阶段门禁 + 精化类型指令位域守卫。
- **下一步**：冻结 `KIR v0.1` 精确指令集与二进制格式规范（`docs/spec/kir-v0.1.md`），同步启动 **Phase 1（KIR SoA Arena + 文本/二进制解析器 + 线性验证器 + KIR 参考解释器）** 代码实现！
