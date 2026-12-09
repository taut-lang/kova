# 04. 跨架构一致性与内建形式化验证

LLVM 长期饱受“跨架构体验割裂”的批评：x86_64/AArch64 一路绿灯，换到 RISC-V、ARM32 或冷门 MCU 就频现 ABI 对不上、合法化生成垃圾代码、甚至隐蔽误编译（Miscompile）。

Kova 通过**三大结构性保障**，从机制上迫使所有架构保持高度一致与高可靠性。

---

## 一、Layer 0：内置声明式 ABI 引擎（`Kova-ABI`）

### LLVM 的历史教训
在 LLVM 中，C 函数 `struct Point { float x; float y; }; Point add(Point a, Point b);` 的调用约定降级**不是由 LLVM 完成的，而是由 Clang 完成的**：
- 在 `x86_64 SysV` 上，Clang 把它改写成 `<2 x float> @add(<2 x float>, <2 x float>)`；
- 在 `aarch64 AAPCS` 上，Clang 把它改写成 `[2 x float] @add([2 x float], [2 x float])`（HFA 规则）；
- 在 `x86_64 Win64` 上，Clang 把它改写成 `i64 @add(i64, i64)`；
- 在 `xtensa-windowed` 上，它又变成拆分的两个 `i32` 通用寄存器参数。

结果导致 Rust、Zig、Swift、Go、以及每一门新语言，都不得不为每一个架构把这套极其繁琐且暗礁密布的规则重新实现一遍！

### Kova 的解法：前端只传语义类型，ABI 降级完全收归后端

在 Kova 中，前端直接向 Layer 0 提交**架构无关的语义签名**：

```text
type %Point = struct { f32, f32 }

fn @add(%Point %a, %Point %b) -> %Point cc("C") {
    ...
}
```

每个 Target Pack 内含一份声明式 **`.kabi` 规则描述**，定义：
- 基本标量与向量的对齐/大小布局（DataLayout）
- 聚合体分类策略（如 SysV Eightbyte Classification、AAPCS HFA/HVA、寄存器打包、超过阈值转隐式 `sret`/栈拷贝）
- 寄存器分配池顺序（整数池、浮点池、窗口映射）与对齐填充（如 ARM32 `i64` 需偶寄存器对齐）
- 可变参数（`va_list`）与中断处理函数（`cc("interrupt")`）的保存策略

**结果**：
1. 任何语言前端（C、Rust、Zig、Taut、自研新语言）接入 Kova 时，**C ABI 降级代码量为 0**；
2. 任何新硬件 Target Pack 发布时，只需写一份几百行的 `.kabi`，**所有前端瞬间自动获得该芯片的完整 C FFI 互操作能力**；
3. 跨架构 ABI 测试只需针对 `Kova-ABI` + `.kabi` 集中做一次，即可覆盖全部前端。

### 双向 FFI 互操作与声明式 C-ABI 桥接 Pass（`kova-abi-bridge`）

现代语言（Taut、Rust、Zig、Odin、Swift、MoonBit 等）内部几乎都倾向使用**更高效的私有调用约定**（如多返回值放寄存器、`(ptr, len)` 切片拆寄存器传递、`Result<T, E>` 非装箱传递、专用寄存器常驻 `Context`/`Arena`/GC 指针、保证尾调用 `tailcc`），而不愿为了兼容 C 让整个程序内部都背负笨重的 C ABI 枷锁。

为此，Layer 0 除了常规直接按 `cc("C")` 编译外，额外内置可复用的 **双向 C-ABI 桥接合成 Pass（`kova-abi-bridge`）**：

1. **导入方向（Internal → C Import）**：
   - 完整支持目标平台精确 `@repr(C)` 布局（字段偏移、对齐、`union`、C 风格 `: N` 位域、平台标量 `c_int`/`c_long`/`size_t`、`varargs`）与各类 C 调用约定（`sysv`/`win64`/`aapcs`/`cdecl`/`stdcall`/`xtensa-windowed`/`xtensa-call0`）；
   - 自动在跨越 C 边界前后保存/恢复语言内部常驻上下文寄存器，并支持语言声明可选的**边界进入/退出轻量钩子**（例如 GC 线程状态切换、或 Taut D-18 的 `ENTER_BLOCKING`/`EXIT_BLOCKING` 阻塞保护）。
2. **导出与回调方向（C Export / C Callback → Internal）**：
   - 语言内部全部函数保持极速私有 ABI（如 `cc("fast")` / `cc("lang_custom")`）；
   - 当某个函数标记为 C 导出（`export cc("C")`）或被取地址作为 C 回调指针（如传给 `qsort`、`pthread_create`、Python C-API、ESP-IDF ISR）时，`kova-abi-bridge` **自动合成一层极薄的 C-ABI Adapter Thunk**：
     - 入口按目标架构精确 C ABI 解包参数与隐藏 `sret`；
     - 按前端声明的**类型封送映射规则**完成轻量转换（如把 C `(ptr, len)` 拆进内部切片寄存器、将内部 `Result<T, E>` 封送为 C 错误码 + out-param 或 `@repr(C)` 结构体、挂载可选边界异常拦截/栈对齐）；
     - 通过 `tailcall` 或直接内联调用内部高速函数本体（**业务函数零重复编译**）。
3. **单一事实源头文件与绑定元数据生成（`kova emit-abi`）**：
   - 因为 `Kova-ABI` 掌握所有目标平台的精确 `@repr(C)` 布局与导出符号签名，可直接产出比特级准确的 **`.h` C 头文件** 与 **结构化 ABI JSON 描述符**（供 Python / Swift / Kotlin / Rust / TypeScript 绑定生成器消费），彻底消灭“手写头文件与实际二进制 ABI 漂移”的顽疾。

---

## 二、能力驱动的统一 Core Legalizer

在 LLVM 中，不同架构各自手写了大量合法化逻辑，导致相同 IR 语义在不同架构上边界行为（如 `sdiv INT_MIN / -1`、移位量超过位宽、非 2 的幂整数 `i24`/`i128`、NaN 规范化）常出现微妙差异。

Kova 采用**能力声明 + 统一内核降级**：

1. Target Pack 在 `.kisa` 中声明一份紧凑的 **Capability Vector**：
   - `legal_int_widths`: 如 `[32]`（MCU）或 `[32, 64]`（现代 64-bit CPU）
   - `legal_float_widths`: 如 `[]`（无 FPU）、`[32]`（ESP32 单精度 FPU）、`[32, 64]`
   - `native_ops`: 位图标记哪些操作有原生指令（如 `has_mul`, `has_div`, `has_clz`, `has_cmov`, `has_atomics`）
   - `addrspace_rules`: 各地址空间的合法访问宽度与对齐约束
   - `libcall_map`: 缺失原生操作时的运行时函数名约定（如 `__divsi3`、`__aeabi_fadd`）
2. **Core Legalizer** 运行一套跨所有架构完全共享的确定性 SSA 改写管线：
   - 宽整数自动按字宽拆分（`i64 -> (lo: i32, hi: i32)`、`i128` 自动递归展开）
   - 窄整数自动提升与显式掩码/符号扩展
   - 缺失操作按统一规则展开为位运算序列（如无 `clz` 时展开标准二分移位）或标准 libcall
   - 向量在无 SIMD 硬件时自动标量化，或按物理 SIMD 宽度自动切分/补齐
   - 非对齐/窄宽度特殊地址空间访问自动展开为对齐读-改-写序列

Target 只有在拥有“比通用降级更优的特殊指令”时，才需要在 `.kisle` 中添加定制覆盖规则。

---

## 三、三层正确性保障与 Target Conformance Kit（`kova-tck`）

要真正消除“冷门架构=Bug 洼地”，光靠人肉 Code Review 是行不通的，必须靠**自动化验证基础设施**：

### 第 1 层：快速线性 IR 验证器（每次开发调试默认开启）
- 校验 SSA 支配性、Block 参数数量与类型匹配、地址空间合法性、LIR 阶段的目标合法性不变量。
- 因为 IR 内存平坦，验证速度极快（毫秒级），可在开发测试中每次 Pass 后自动运行。

### 第 2 层：Target Pack 编译期 SMT 规则等价性验证（AOT Verified Backend）
当硬件厂商运行 `kova pack build xtensa-esp32s3` 打包 `.ktpk` 时：
- 如果 `.kisa` 提供了指令操作语义（`sem = { ... }`），打包工具可调用可选 SMT 后端（如 Bitwuzla / Z3，借鉴 Alive2 & Souper 思路）：
  - **自动验证每一条 `.kisle` 选指规则**：证明规则左侧的 LIR 语义在所有位宽输入下与右侧生成的 MIR 指令序列语义严格等价（包括溢出与标志位边界）！
  - **自动验证 `compresses` 压缩关系**：证明 16-bit 压缩指令与 32-bit 完整指令在守卫条件下语义完全等价！
  - **自动验证编码/解码往返一致（Encode-Decode Roundtrip）**：确保位图定义无位域重叠或截断错误。

### 第 3 层：零硬件依赖的差分测试套件（`kova-tck`）
许多小众芯片（乃至尚未流片的新 RISC-V/NPU 芯片！）根本无法在 GitHub Actions 里接真机测试。
Kova 内建 `kova-tck`（Target Conformance Kit）：
1. **KIR 参考解释器**：作为全局语义黄金标准（Golden Oracle），直接执行任意 KIR 程序并记录内存轨迹与返回值。
2. **`.kisa` 自动生成的轻量功能仿真器**：直接读取 Target Pack 的 `isa.bin`（位图解码 + 操作语义），无需 QEMU、无需物理开发板，即可直接执行编译产物。
3. **自动化完备性审计与差分模糊测试（借鉴 Taut `D-16` 双层完备性框架）**：
   - **Layer A（100% 穷举笛卡尔完备性门禁）**：针对每个 `.ktpk` Target Pack，静态穷举检查 `KIR Core Op × 合法/非法位宽 × AddrSpace × CallingConv` 全矩阵，零通配符遗漏，确保每条合法化与 ABI 规则都显式闭合；
   - **Layer B（确定性 2-Way Pairwise Covering Array + 多路差分校验）**：正交组合 `OptTier × CallingConv × ControlFlow × OverflowMode × RegPressure × Spill/ConstantIsland` 维度（含显式负控测试），同时喂给 `KIR 解释器`、`Tier-0 JIT`、`Tier-2 AOT` 与 `KISA 功能仿真器（或真机/QEMU）`，逐比特比对返回值与内存轨迹；
   - **结构化 IR Fuzzer（`--deep` 模式）**：持续生成随机合法无 UB 的 KIR 函数，覆盖深递归窗口溢出、长函数字面量池越界、非对齐访存、分支松弛震荡边界与复杂 C-ABI 结构体互调。

> **工程意义**：当 Espressif 或芯片初创公司开发完一个新 Target Pack 时，只要跑绿 `kova-tck --pack mychip.ktpk`，就能在流片之前、在零真机 CI 环境下，获得接近 Tier-1 架构的正确性信心。
