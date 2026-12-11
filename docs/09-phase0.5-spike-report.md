# 09. Phase 0.5 宿主就绪度探针实测报告（历史里程碑档案）

> **档案说明**：本文为 Phase 0.5（2026-12-09）选型探针的原始实测记录，留存供历史溯源。探针中提到的 `linear record + inout self` 边界问题已在 Taut PR #178 中彻底修复，早期 65 行 C `MAP_JIT` 胶水也已由 100% 纯 Taut `@target` PAL（[backend/pipeline/jit_pal.taut](../backend/pipeline/jit_pal.taut)）完全取代。当前最新基线请见 [README.md](../README.md) 与 [roadmap.md](roadmap.md)。

- **测试日期**：2026-12-09（基于 `taut-lang/taut` `4bb4475` PR #164/#165/#166 二次复测）
- **测试环境**：macOS `arm64`（Apple Silicon, 16 cores），`Apple clang 21.0.0`，`rustc 1.100.0`
- **当时 Pinned Taut 版本**：`taut 0.4.0`（含 `D-19`–`D-21`）
- **复现命令**：`bash spikes/host-readiness/run_all.sh`

---

## 一、总结论：4/4 全绿，PR #164–#166 落地后 AoS 16B `List[InstData]` 性能跃升 6.7×！

四项底盘关键风险探针全部一次性真机通过；在 Taut 合入来自 Kova 反馈的 7 项改进（`4bb4475`）后复测，关键指标全面爆发：

| 探针 | 代码路径 | PR #164–#166 升级后实测结果 | 状态 |
| :--- | :--- | :--- | :--- |
| **Spike 1：1M 16B 平坦 Arena + L0 证明 + 线性门禁** | `spikes/host-readiness/spike1_flat_arena.taut` | **16B 紧凑 AoS `List[InstData]`（`TAG_FLAT_POD_LIST=21`）**：构建从 7.14ms 骤降至 **1.052 ms / 1M insts**（**~9.5 亿 inst/s！**），SSA 验证 **0.681 ms / 1M insts**（**~14.7 亿 inst/s！**），3 轮 3,000 次 push 堆分配从 `3008` 降至 **`allocs=8, live=0`**！且新验证 `while i < n { xs.push(...) }` 后 **L0Fast 零运行期保护自动推断 `len(xs) == n`**（`allocs=4, live=0`） | **PASS** |
| **Spike 2：多线程并行编译 Arena（8M insts）** | `spikes/host-readiness/spike2_parallel_compile.taut` | 4,000 函数 × 2,000 指令 = 8,000,000 指令：`1T = 47.18ms` → `2T = 21.74ms (2.17×)` → `4T = 10.52ms (4.48×)` → **`8T = 5.69ms (8.30×)`**，1/2/4/8 线程哈希 **比特级一致**，Perceus **`live=0`** | **PASS** |
| **Spike 3：C-ABI 静态/动态库导出与符号隔离** | `spikes/host-readiness/spike3_cabi_export/` | `--lib static`（44 KB `libkova_probe.a`）双宿主 C & Rust 10,000 次 FFI 零冲突一致；**`--lib shared` 实测 `0` 个内部 `_taut_*` 符号泄漏**；**`--lib static --no-runtime` 实测 2.5 KB (`2,608 B`)，`0` 个 `_taut_rc_*` 符号** | **PASS** |
| **Spike 4：Apple Silicon `MAP_JIT` + 零拷贝切片 + L0 位域证明** | `spikes/host-readiness/spike4_map_jit/` | 纯 Taut 编写的 7 个 AArch64 编码器全部以 **100% L0Fast（0 次 L1-Z3）** 证明位域无重叠 `(hi & lo) == 0` 与零截断 `as UInt32` 窄化；通过 **`ffi.with_bytes_slice`** 零拷贝单次 `memcpy` 写入 `MAP_JIT`，发射+W^X 仅 **14.6–20.1 µs**，执行 100 万次原生循环 **248–276 µs**，产物 **36.5 KB** | **PASS** |

---

## 二、最新实测结论与 1 条新发现的 Taut 边界缺陷记录

### 1. 内存布局正式反转升级：采用 16B 紧凑 AoS `List[InstData]` 作为主热数组！
在 Taut PR #164（`TAG_FLAT_POD_LIST = 21`）落地前，`List[InstData]` 占 32B/elem 且有临时堆分配；PR #164 落地后复测证实：
- `List[InstData]`（4×`Int32`）现为精确 **16 字节/指令**、**零单指令堆分配**、单流连续缓存访问；
- 构建速度达 **1.05 ms / 1M insts**（比 4 个独立 SoA 数组快 **4.95×**），验证速度达 **0.68 ms / 1M insts**（比 4 个独立数组快 **1.55×**）！
- 因此 Kova Phase 1 正式选用 **16B 紧凑 `List[InstData]`** 存放热指令流 + 独立冷表（`source_locs` / `names`），兼顾极限吞吐与高可读性！

### 2. 复测顺带捕获的 1 条 Taut 极小边界 Bug（供后续顺手修复）
- **最小复现**：当 `linear record` 变量在循环内先经 `inout self` 方法修改（如 `b.emit()`），再由消费型 `fn seal(self)` 消费时，AOT Perceus 计数出现每轮循环泄漏 1 个对象（3 轮 → `live_objects = 3`）；不使用 `inout self` 而直接构造后消费 `seal(self)` 时 `live_objects = 0` 完全正常。
- **Phase 1 应对**：Kova 的 `LinearBlockSealer` 在 Phase 1 暂采用纯值/消费式封口（`live = 0` 严格零泄漏），待 Taut 修复该 `linear record + inout self` RC 释放边界后再无缝切换回原地追加写法。

---

## 三、正式进入 Phase 1 的就绪确认

Phase 0.5 的全部风险假设已通过真机硬数据验证闭环：
- **宿主语言定型**：`taut >= 0.4.0`（`taut.toml` 锁定 `min_taut_version = "0.4.0"`）+ 极薄跨平台系统 C shim。
- **数据结构定型**：16B 紧凑 `List[InstData]` 平坦 Arena + 独立冷元数据表 + `linear record` 管线阶段门禁 + `BvBoundsUnsat` 位域守卫。
- **正式开工 Phase 1**：冻结 `docs/spec/kir-v0.1.md`，实现 KIR Arena、解析器、打印器、`.kbc` 二进制编解码、线性验证器、KIR 参考解释器与 `kova` CLI！
