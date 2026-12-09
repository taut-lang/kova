# 02. 数据导向 IR（KIR）与分级优化架构

本文阐述 Kova 中层 IR（`KIR`）的内存表示、语义设计以及如何通过「分级编译 + `aegraph`」同时实现极速开发构建与高水准生产代码质量。

---

## 一、数据导向平坦内存模型（DOD / SoA）

LLVM 的缓慢很大程度上源于对象图分散在堆上。Kova 的核心原则是：**把编译器当成高性能数据批处理引擎，而不是图论 OOP 框架**。

### 1. 紧凑句柄与定长指令记录

所有 IR 实体使用 32 位密集整数索引（句柄），彻底消除 64 位裸指针追踪：

```rust
// 概念示意（不绑定最终实现语言）
struct InstId(u32);
struct ValId(u32);
struct BlockId(u32);
struct TypeId(u32);
struct AddrSpaceId(u16);

/// 固定 16 字节指令主记录（缓存行 64B 可并排装入 4 条完整指令！）
#[repr(C)]
struct InstData {
    opcode: u16,      // ~64 个核心操作码 + 扩展区间
    flags:  u16,      // nuw / nsw / exact / volatile / atomic_ord / fast_math
    ty:     u16,      // 紧凑内建或局部 intern 的 TypeId
    extra:  u16,      // 辅助索引（立即数池 / 内存属性 / 地址空间 / 调用签名）
    arg0:   u32,      // 第一操作数 ValId，或操作数切片起始偏移
    arg1:   u32,      // 第二操作数 ValId，或操作数数量
}
```

### 2. Structure-of-Arrays（SoA）函数 Arena

一个函数的全部 IR 数据紧凑排布在若干连续数组（冷热分离）中：

```
FunctionArena:
  // 热数据（优化与选指高频扫描，极致 L1/L2 命中率）
  insts:          Vec<InstData>      // 16B × N
  blocks:         Vec<BlockData>     // { inst_start, inst_len, param_start, param_len, term }
  arg_pool:       Vec<ValId>         // 变长操作数（call / switch / block_args）紧密池
  consts:         Vec<u64>           // 常量与大立即数侧表

  // 冷数据（仅在验证、报错、调试信息输出时访问，绝不污染热缓存行）
  source_locs:    Vec<SrcLoc>        // 调试行号与内联栈
  value_names:    SparseMap<ValId, StrId>
```

**对比**：
- LLVM：每条指令 ~128–200 字节 + Use 链表节点 + 堆分配碎片 → 1 万条指令函数占用 ~2MB 且随机跳跃。
- Kova：每条指令 ~16–24 字节连续排布 → 1 万条指令函数仅占 ~200KB，顺序遍历几乎 100% 硬件预取命中。

---

## 二、KIR 语言与语义核心设计

### 1. Block-Parameter SSA（彻底废除 Phi 节点）

借鉴 Swift SIL、MLIR 与 Cranelift 的成熟经验，KIR 用**带参数的基本块（Basic Block Parameters）**取代传统 Phi 节点：

```text
// KIR 文本表示示例（.kir）
fn @sum_iram(ptr<iram> %base, u32 %n) -> u32 cc("C") {
entry:
    jmp loop(%i = i32 0, %acc = i32 0)

loop(i32 %i, i32 %acc):
    %cond = icmp.ult %i, %n
    br %cond, body, exit(%acc)

body:
    %addr = ptr.add %base, %i, scale=4
    %val  = load.i32.align4 %addr
    %acc2 = add.wrap %acc, %val
    %i2   = add.nuw %i, i32 1
    jmp loop(%i2, %acc2)

exit(i32 %result):
    ret %result
}
```

**工程红利**：
- 彻底消除 Phi 节点必须置顶、前驱边修改时 Phi 同步维护、Critical Edge 拆分与 Lost-Copy 难题。
- 跳转传参与函数调用传参语义高度统一，大幅简化代码移动、循环变换和寄存器分配时的 Parallel Copy 生成。

### 2. 显式地址空间与硬件访问语义（一等公民）

为原生支撑嵌入式 MCU（ESP32 IRAM/DRAM/Flash）、GPU（Global/Shared/Local）和异构内存：
- 指针类型显式携带地址空间标签：`ptr<as0>`（默认平坦内存）、`ptr<iram>`、`ptr<flash>`、`ptr<mmio>`。
- 不同地址空间在 Target Pack 中声明自身属性（指针位宽如 16/24/32/64 位、最小合法读写宽度如 32-bit only、是否只读、是否禁止推测加载）。
- **收益**：核心优化器不会错误地把 `mmio` 或 `flash` 指针做非法合并/投机提升；Core Legalizer 会自动把对 `iram` 的 1 字节读取降级为 32 位对齐读写，无需前端或后端打补丁。

### 3. 精简正交核心指令集（~60 条核心 Op）

拒绝 LLVM 的指令 + 数千个历史遗留 Intrinsic 膨胀：
- **整数/位运算（~20）**：`add/sub/mul/sdiv/udiv/srem/urem`、**全位宽带溢出检测运算 `add.ovf/sub.ovf/mul.ovf`**（直接映射硬件溢出标志 `adds+b.vs`/`add+jo`，经前端证明安全时直接降级为零开销 `add.nsw`/`add.wrap`）、`and/or/xor/shl/lshr/ashr`、`clz/ctz/popcnt/bswap/bitrev`、`add_carry/mul_wide`（供 Legalizer 统一表达多字宽算术）
- **浮点运算（~10）**：`fadd/fsub/fmul/fdiv/fsqrt/fma/fmin/fmax/fneg/fabs` + 显式舍入/FMA 标志，标准类型位宽原生纳入 **`f16`/`bf16`/`f32`/`f64`**（无硬件支持时由 Core Legalizer 统一自动升降级，赋能边缘 AI 与异构计算）
- **比较与选择（~4）**：`icmp`、`fcmp`、`select`、`freeze`
- **类型转换（~6）**：`zext/sext/trunc/bitcast/itof/ftoi`
- **内存与同步（~8）**：`stack_slot`（可选 `noescape` 标注）、`ptr.add`、`load`、`store`、`memcpy/memset`、`atomic.rmw`、`atomic.cmpxchg`、`fence`/`barrier`（原生携带显式执行作用域 `scope(thread | warp | block | device | system)`，CPU 与 GPU/NPU 语义统一）
- **控制流（~7）**：`jmp`、`br`（自带 2-bit `hot`/`cold` 分支提示，指导冷热段分离）、`switch`、`call`、**`tailcall`**（配合 `tailcc` 跨架构保证不爆栈，赋能函数式/代数效应/Actor/状态机）、`ret`（原生支持**多值返回**，服务 `Result`/`fallible`/`(v, ok)`）、`trap`、`unreachable`
- **别名与效应标注（轻量正交元数据）**：用显式 `alias_scope` 与正交效应位集 `effect(pure | read | write | alloc | sync)` 替代 LLVM 脆弱且相互冲突的几十个属性，服务 Rust/Hylo/Austral/Lean 4/Roc 的所有权与 RC 优化
- **向量与目标扩展（~7）**：固定/可伸缩 SIMD 原语（`splat/extract/insert/shuffle/vreduce/vmovemask` 16B 位掩码探测，跨 NEON/AVX2/RVV/Wasm `v128` 一致降级）+ 强类型命名空间 `target.op("xtensa.pie.mac", ...)`（由 Target Pack 声明式校验其类型与副作用，而非黑盒字符串！）

### 4. 干净的未定义行为模型（消灭 `undef` 历史债务）

LLVM 中同时存在 `undef` 与 `poison` 造成了持续十年的优化 Soundness Bug。Kova 从零采用学术界已达成共识的简化模型：
- **彻底取消 `undef`**，只保留单调传递的 **`poison`**（溢出/越界移位等违约结果）与显式 **`freeze`**（将 `poison` 冻结为任意固定位模式）。
- 这使基于 SMT（Alive2 风格）的优化规则与选指规则验证变得极其干净、可判定。

---

## 三、分级编译与优化架构（Tier 0 ~ Tier 3）

Kova 不强迫每个场景都背负同一套沉重的优化成本，而是通过**同一套 IR 与后端基础设施**提供平滑的 4 档编译策略：

| 档位 | 目标场景 | 速度目标（相对 LLVM `-O2`） | 质量目标（相对 LLVM `-O2`） | 核心管线策略 |
| :--- | :--- | :--- | :--- | :--- |
| **Tier 0 (`-O0` / JIT)** | 日常开发、热重载、即时编译 | **15x ~ 25x**（>50–100 MB/s） | 优于 LLVM `-O0` | 跳过中端优化；单遍流式 Legalize + 贪心 KISLE 选指 + 极速单遍局部/线性寄存器分配（借鉴 TPDE/fastalloc） |
| **Tier 1 (`-O1`)** | 测试构建、CI、快速发布 | **6x ~ 10x** | ~85% ~ 90% | 单遍融合前向优化（SCCP + 局部 GVN + 简单内联 + 死代码消除）+ 线性扫描带轻量拆分 RA |
| **Tier 2 (`-O2`)** | 生产发布默认档 | **4x ~ 7x** | **~92% ~ 96%** | **`aegraph` 统一中端优化** + 循环优化/向量化 + SSA 图着色/压力感知 RA + 轻量调度 |
| **Tier 3 (`-O3` / `-Oz`)** | 极致吞吐 / 极限代码体积（MCU） | **2x ~ 4x** | 逼近 98%+ / 极限小体积 | 并行 Summary-Based Thin-LTO + 跨函数特化；`-Oz` 开启代码提纲（Outlining）、压缩指令偏好与共享字面量池 |

### 为什么 Tier 2 选择 Acyclic E-Graphs (`aegraph`) 取代多遍 `InstCombine`？

LLVM 在 `-O2` 中最大的“慢与乱”来源之一是反复循环调用 `InstCombine` + `GVN` + `LICM` + `SCCP`——因为存在经典的**相序问题（Phase Ordering Problem）**，Pass A 创造了 Pass B 的机会，Pass B 又创造了 Pass A 的机会，只能靠反复重跑硬磨。

Cranelift 已经在大规模生产中验证了 **Acyclic E-Graph（`aegraph`）** 的威力：
1. **单遍融合**：在一次前向扫描中同时完成：
   - 值编号去重（GVN）
   - 常量折叠与代数化简（`x * 2 -> x << 1`、位域合并、冗余掩码消除等，通过声明式重写规则表达）
   - 循环不变代码外提（LICM）与冗余分支剪枝
2. **有界非发散**：不像传统全饱和 e-graph 存在指数爆炸风险，`aegraph` 保持无环结构与严格节点预算，时间复杂度稳定近线性 $O(N)$。
3. **目标成本模型驱动提取（Cost-Driven Extraction）**：在从等价类（e-class）中挑出最优表达式时，直接查询 Target Pack 暴露的**代价向量（Latency / Size）**：
   - 在 `-O2` 下选延迟最小形式（例如把乘法展开成移位加）；
   - 在 `-Oz` 下选字节数最小形式（例如保留单条 16-bit 乘法指令以省 Flash 空间）！

---

## 四、统一寄存器分配框架（适应 8 寄存器 MCU 到 32 寄存器大核）

嵌入式架构与桌面架构在寄存器分配上差异巨大（例如 x86/ARM Thumb/AVR/Xtensa 寄存器紧缺、存在寄存器对/子寄存器/固定隐式寄存器约束），Kova 设计了**插件化策略、统一接口**的 SSA 寄存器分配层：

- **分配前保持 MIR SSA**：利用 SSA 弦图（Chordal Graph）性质，在溢出决策（Spill）与颜色指派（Coloring）解耦的基础上，大幅降低图着色开销，并天然支持廉价的**重物质化（Rematerialization）**（对于常量或廉价地址计算，直接重新生成指令而非溢出到栈——对 RAM 紧缺的 MCU 尤其关键）。
- **两档分配器共用同一约束模型（RegClass / Alias / Fixed / Clobber / Windowed）**：
  - `FastRA`（Tier 0）：逆向单遍分配，微秒级完成；
  - `SsaRA`（Tier 1~3）：带压力感知、活跃区间拆分（Live-Range Splitting）与拷贝合并（Coalescing）的 SSA 分配器，原生支持寄存器对（如 `r0:r1` 存 `i64`）与窗口寄存器轮转约束。
