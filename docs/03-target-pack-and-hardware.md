# 03. Target Pack 体系与硬件一等支持（ESP32 / Xtensa 压力测试）

本文重点回答 Kova 最核心的架构创新：**如何彻底打破 LLVM「进上游难、树外维护死」的僵局，让 Espressif（Xtensa）、RISC-V 私有扩展芯片、MCU、DSP 乃至定制 NPU，都能在几天内实现高质量的树外支持？**

---

## 一、核心范式反转：Target Pack（`.ktpk`）

在 LLVM 中，一个目标架构是**散布在十几个目录里的硬编码 C++ 代码**，必须和编译器一起编译发布。
在 Kova 中，一个目标架构是一个**自包含、版本化、可动态加载的数据与插件包（Target Pack, `.ktpk`）**，地位等同于操作系统中的驱动程序包或 Vulkan ICD：

```bash
# 开发者无需下载“特供版编译器”！使用官方标准 kova 二进制即可：
kova target add espressif/xtensa-esp32s3@1.2.0
kova build --target xtensa-esp32s3 -Oz app.kir -o app.elf

# 甚至支持命令行实时叠加私有指令扩展 Overlay：
kova build --target riscv32imac --overlay ./my-custom-ai-ext.ktpk app.kir
```

### Target Pack（`.ktpk`）内部解剖

一个 `.ktpk` 是一个标准压缩归档包（支持签名与哈希校验），包含 5 个高度内聚的组件：

```
xtensa-esp32s3.ktpk
├── manifest.toml        # 元信息、Target Contract 语义版本号、父包/Overlay 依赖、CPU Feature 矩阵
├── isa.bin              # 由 .kisa 编译生成的紧凑二进制表：寄存器模型、指令编码/解码表、代价模型、可选语义
├── abi.bin              # 由 .kabi 编译生成的声明式调用约定状态机表
├── isel.bin             # 由 .kisle 编译生成的确定性指令选择决策树（DFA/Trie，零解释开销）
└── hooks.wasm (可选)     # 跨平台 Wasm Component 沙箱插件：仅用于无法声明式表达的极少数奇异 Pass / 硅片勘误
```

**为什么可选逃生钩子用 WebAssembly Component（Wasm）？**
1. **一次构建，全平台宿主机运行**：Espressif 只需发布**一份** `xtensa-esp32s3.ktpk`，无论开发者在 macOS Apple Silicon、Linux x86_64 还是 Windows ARM64 上运行 Kova，都能直接加载运行，彻底免去维护多宿主二进制矩阵的痛苦。
2. **严格的 API 边界与内存安全**：Target 插件无法越界触碰编译器内部 C++ 对象指针，倒逼核心与目标之间维持干净、向后兼容的语义版本化 **Target Contract（`contract_api = "1.x"`）**。
3. **热路径零 Wasm 开销**：95% 的热路径工作（合法化、KISLE 规则匹配、寄存器分配、编码发射）全部由宿主原生引擎直接解释/执行 `.bin` 紧凑表完成；`hooks.wasm` 只在极少数特定 Pass（如特殊硬件勘误修复或复杂 VLIW 打包）被按函数批处理调用。对于官方内置 Tier-1 目标（`x86_64`/`aarch64`/`riscv64`），同一套接口也可零改动静态链接进核心以追求极限速度。

---

## 二、声明式硬件描述三件套（取代 TableGen + 5 万行 C++）

Kova 用三份职责单一、强类型、可静态分析的小型 DSL 替代 LLVM 混乱的 TableGen：

### 1. `.kisa` — 硬件机器模型与指令编码（Single Source of Truth）

一份 `.kisa` 同时驱动 **汇编器、反汇编器、二进制编码器、代价模型、以及可选的功能仿真器**：

```text
// 示例片段：Xtensa 指令与硬件模型声明（概念语法）
arch xtensa_core {
    endian = little
    code_align = 1
    min_inst_bits = 16

    addrspace dram  { ptr_bits = 32, min_access_bits = 8,  align_required = false }
    addrspace iram  { ptr_bits = 32, min_access_bits = 32, align_required = true  }
    addrspace flash { ptr_bits = 32, min_access_bits = 32, readonly = true        }

    // 原生支持窗口寄存器文件建模！
    regfile a : u32[16] {
        windowed = { phys_count = 64, shift_steps = [4, 8, 12] }
        sp = a1
    }
    regfile b : u1[16] {}  // 布尔谓词寄存器
    regfile special { sar: u6, lbeg: u32, lend: u32, lcount: u32 }

    // 指令格式 + 精确位图 + 汇编语法 + 字节大小 + 可选操作语义
    inst add(r: a, s: a, t: a) {
        size = 3 bytes
        asm  = "add {r}, {s}, {t}"
        bits = [0x8:4, r:4, s:4, t:4, 0x0:4, 0x0:4]
        cost = { latency = 1, size = 3 }
        sem  = { r = s +% t }
    }

    // 16-bit Density 压缩变体（自动关联给核心指令压缩 Pass）
    inst add_n(r: a, s: a, t: a) compresses add {
        requires = feature(density)
        size = 2 bytes
        asm  = "add.n {r}, {s}, {t}"
        bits = [r:4, s:4, t:4, 0xA:4]
        cost = { latency = 1, size = 2 }
        sem  = { r = s +% t }
    }

    // 声明字面量池能力，自动激活核心 Constant Island Pass
    literal_pool {
        load_inst = l32r
        direction = backward
        max_offset = -262144
        align = 4
    }
}
```

### 2. `.kisle` — 强类型声明式指令选择规则（借鉴 Cranelift ISLE）

完全类型检查、支持优先级与特性守卫（Feature Guard），AOT 编译为极速决策树（`isel.bin`）：

```text
// LIR -> MIR 声明式模式匹配
rule (add_i32 x y) => (xtensa.add x y)

// 利用硬件特性与立即数范围自动匹配更优指令
rule [prio = 10] (add_i32 x (const_i32 imm))
    if imm.in_range(-128..=127)
    => (xtensa.addi x imm)

// 自动匹配 Xtensa 特色：左移 1/2/3 位并相加（ADDX2/ADDX4/ADDX8）
rule [prio = 20] (add_i32 (shl_i32 x (const_i32 2)) y)
    => (xtensa.addx4 x y)
```

### 3. 可组合扩展 Overlay（专治“芯片家族碎片化”与 RISC-V 定制生态）

现代芯片不再是铁板一块的固定 ISA，而是“**基础核 + 几十个可选扩展 + 厂商私有指令**”的乐高积木。

Kova 原生支持 **Target Pack 组合（Composition / Overlay）**：

```toml
# esp32s3.toml — 组合式定义，无需复制粘贴一万行基础代码
[target]
name = "xtensa-esp32s3"
extends = [
    "xtensa-core@1.0",
    "xtensa-windowed@1.0",
    "xtensa-density@1.0",
    "xtensa-loop@1.0",
    "xtensa-fp32@1.0",
    "espressif-pie-simd@1.0",  # 仅 300 行：新增 128-bit Q 寄存器与向量 MAC 规则
]
```

同理，RISC-V 芯片厂商开发 `ESP32-P4`、`玄铁 C910` 或定制 AI 协处理器时，只需写一个几百行的 Extension Overlay Pack，声明新寄存器、新指令位图、Intrinsic 签名与几条 KISLE 规则，即可无缝叠加在标准 `riscv32` / `riscv64` 之上！

---

## 三、端到端压力测试：用 ESP32 / Xtensa 检验 Kova 的架构成色

历史上许多“优雅的精简编译器”在遇到真实世界奇异 MCU（如 Xtensa、AVR、MSP430）时瞬间崩塌。我们把 **ESP32 / Xtensa 最棘手的 6 大硬件特性**直接摆上桌面逐一检验：

| # | ESP32 / Xtensa 的棘手硬件特性 | LLVM 中的痛苦现状 | Kova 中的原生解法 |
| :--- | :--- | :--- | :--- |
| **1** | **窗口寄存器（Windowed ABI：`CALL8`/`ENTRY`/`RETW`）** | 强行魔改 callee-saved 与 FrameLowering，大量散落 C++ 特判 | `.kisa` 原生建模 `windowed` 寄存器文件；`.kabi` 声明调用窗口步长（4/8/12）与寄存器映射关系；通用序言/尾声模板直接消费窗口描述 |
| **2** | **`L32R` 负偏移字面量池（Literal Pool）** | 后端不得不手写复杂易错的专属 ConstantIslandPass | Kova 核心内建**通用 Constant Island Pass**（同时服务 Xtensa `L32R`、ARM Thumb、SuperH 等），目标只需在 `.kisa` 声明方向、最大距离与对齐即可零代码开启 |
| **3** | **16/24-bit 混合密度指令 & 短分支松弛** | MC Relaxation 与自定义压缩 Pass 逻辑割裂 | `.kisa` 中通过 `compresses` 标注指令压缩关系；核心内建**统一指令压缩 + 分支松弛迭代布局 Pass**（同时服务 RV32C、Thumb-2、Xtensa Density） |
| **4** | **零开销硬件循环（`LOOP` / `LOOPNEZ`）** | 需单独编写复杂的 MIR/IR 硬件循环变换 Pass | Kova 核心提供可选的**通用 Hardware Loop Idiom Pass**（复用服务 Xtensa、ARM MVE、Hexagon、PPC），目标只需声明循环指令与嵌套深度上限 |
| **5** | **IRAM / DRAM / Flash Harvard 约束**（如 IRAM 仅支持 32-bit 对齐访问） | 前端/运行时被迫手写特殊宏，或极易触发 LoadStoreError 硬件异常 | `addrspace` 为 KIR 一等类型属性；Core Legalizer 读到 `iram.min_access_bits = 32` 自动把 `load.i8`/`store.i8` 合法化为 32 位对齐读写 + 位操作 |
| **6** | **芯片硅片勘误（Silicon Errata，如 ESP32 Rev0/1 PSRAM Cache Bug）** | 污染通用后端逻辑或硬塞大量子目标开关 | 隔离在一个仅 50 行的独立勘误 Overlay（如 `esp32-rev1-errata.ktpk`）中，通过 Post-RA MIR `hooks.wasm` 注入指令间 NOP/屏障，零污染核心代码 |

---

## 四、渐进式 Bring-Up 体验（从零到点亮 LED 只需数天）

为了让新硬件的起步门槛降到历史最低，Kova 设计了**三级成熟度阶梯**：

- **Level 0（极速冷启动，~500–1200 行 `.kisa/.kabi/.kisle`）**：
  只需描述基本寄存器、最简 32 位加减位运算/访存/分支编码 + 调用约定。其余所有操作（`i64` 算术、软浮点、乘除、非对齐访存、`memcpy`）**全部由 Kova Core Legalizer 自动降级兜底**！数天内即可跑通 `kova-tck` 并生成可烧录的 ELF/BIN。
- **Level 1（生产嵌入式级，~2000–3500 行）**：
  开启核心内置的 Constant Island、Density 压缩、Hardware Loop，补充寻址模式与 `-Oz` 尺寸代价，代码体积与速度进入生产可用区间。
- **Level 2（极致性能级）**：
  补充流水线延迟模型、SIMD/PIE 向量规则与芯片特有勘误/优化 Hook。
