# KIR v0.1 正式规范（Kova Intermediate Representation）

> **版本**：`v0.1`（对齐 `kova 1.3.4` 冻结生产规范）
> **性质**：规范性设计规格，与 [ir/types.taut](../../ir/types.taut) 保持 1:1 严格对齐。

---

## 1. 内存与身份模型（16-Byte Flat Arena）

每个函数 `KirFunc` 是一块自包含、线程私有、可批量复用的平坦 Arena：

### 1.1 16 字节定长指令记录（`InstData`）

```taut
pub record InstData {
    op_flags Int32   // [15:0] opcode (u16) | [31:16] InstFlags (u16)
    ty_extra Int32   // [15:0] TypeId (u16) | [31:16] extra (subop / callee / block / align / IntrinId)
    arg0     Int32   // ValId | const_idx | arg_pool_start | slot_size
    arg1     Int32   // ValId | arg_count | align | extra_idx
}
```

- **统一稠密 `ValId`**：指令在 `fn.insts` 中的下标 `i` 即为其 `ValId = i`（`0 <= i < len(fn.insts)`）。
- **块参数一等指令化**：每个基本块 `bb` 占据 `fn.insts` 中的连续切片 `[inst_start .. inst_start + inst_count)`：
  - 前 `param_count` 条指令必须为 `OP_PARAM`（定义该块的 SSA 参数值）；
  - 最后 1 条指令必须为终结指令（`OP_JMP` / `OP_BR` / `OP_SWITCH` / `OP_TAILCALL` / `OP_RET` / `OP_TRAP` / `OP_UNREACHABLE`）；
  - 中间不得出现 `OP_PARAM` 或终结指令。
- **辅助池与零膨胀旁表**：
  - `consts: List[Int64]`：存放 64 位整数常量与 IEEE-754 位模式；
  - `arg_pool: List[Int32]`：存放变长操作数列表（`call` / `tailcall` / `jmp` / `br` / `ret` / `select` / `switch` / `intrin` / `target_op`）；
  - `blocks: List[BlockData]`：每个基本块 16 字节紧凑记录 `{ inst_start, inst_count, param_count, flags }`；
  - `SrcLocTable`：独立行号旁表，供 `-g` 逐指令 DWARF v4 `.debug_line` 发射，**不增加热指令字节宽度**。

---

## 2. 类型系统（`TypeId`）与全局段（`DataKind`）

| TypeId | 语法名 | 位宽（字节） | 说明 |
| :---: | :--- | :---: | :--- |
| `0` | `void` | 0 | 无返回值指令（`store` / 终结指令 / `assume` / `assert`） |
| `1` | `i1` | 1 | 布尔 / 1-bit 整数（值域 `0..=1`） |
| `2` | `i8` | 1 | 8 位整数 |
| `3` | `i16` | 2 | 16 位整数 |
| `4` | `i32` | 4 | 32 位整数 |
| `5` | `i64` | 8 | 64 位整数 |
| `6` | `f16` | 2 | IEEE-754 binary16（低精度 AI/GPU 槽位） |
| `7` | `bf16` | 2 | Brain Float 16（低精度 AI/GPU 槽位） |
| `8` | `f32` | 4 | IEEE-754 单精度浮点 |
| `9` | `f64` | 8 | IEEE-754 双精度浮点 |
| `10` | `ptr<as0>` | target | 默认平坦地址空间指针（`dram`） |
| `11` | `ptr<iram>` | target | 嵌入式指令 RAM（如 ESP32 仅支持 32-bit 对齐读写） |
| `12` | `ptr<flash>` | target | 只读 Flash 地址空间 |
| `13` | `ptr<mmio>` | target | 外设寄存器（禁止推测/消除） |
| `14` | `ptr<shared>` | target | GPU Workgroup Shared / Threadgroup 内存 |
| `15` | `ptr<local>` | target | GPU/NPU 线程私有片上内存 |
| `16` | `v128` | 16 | 128-bit 便携向量（AArch64 NEON / x86_64 SSE2–AVX2 / RVV / Wasm SIMD128） |

### 模块级全局数据段（`DataKind`，`@ffi.repr(UInt8)`）
- `data @name = "...", align A`（`Rodata = 0`）：只读常量数据（`.rodata` / `__TEXT,__const` / `.rdata`），支持 `DataReloc`（vtable / 函数指针表）
- `data.mut @name = "...", align A`（`Data = 1`）：可写已初始化全局数据（`.data` / `__DATA,__data`）
- `bss @name = N, align A`（`Bss = 2`）：可写零初始化全局缓冲（`.bss` / RW `__DATA` / Wasm 零区）
- `tls @name = "...", align A`（`Tls = 3`）：原生线程局部存储（`__thread_data` / `.tdata` / `.tls$`）

---

## 3. 正交四维 ABI、符号属性与指令标志

### 3.1 调用约定（`CallConv`，`@ffi.repr(UInt8)`）
`0`=`fast` · `1`=`c` · `2`=`tailcc`（跨架构保证 O(1) 栈尾调用）· `3`=`interrupt` · `4`=`stdcall` · `5`=`win64` · `6`=`sysv`

### 3.2 正交符号与保存属性（`KirFunc.sym_flags`）与参数属性（`param_attrs`）
- **链接与可见性**：`SYM_LINK_LOCAL`（bit 0）、`SYM_LINK_WEAK`（bit 1）、`SYM_VIS_HIDDEN`（bit 2）、`SYM_INIT_CTOR`（bit 3，`.init_array`/`__mod_init_func`/`.CRT$XCU`）
- **内联提示**：`SYM_ALWAYS_INLINE`（bit 4）、`SYM_NO_INLINE`（bit 5）
- **正交寄存器保存**：`SYM_PRESERVE_MOST`（bit 6，冷慢路径保存 caller-saved GPRs）、`SYM_PRESERVE_ALL`（bit 7，保存全部 GPR+FPR/VEC），可与任意 `CallConv` 正交组合
- **参数/返回属性**：`PATTR_NOALIAS`（bit 0）、`ctx(0..3)` 上下文固定槽位（`PATTR_HAS_CTX` + 2-bit 槽号），与 C 可变参数（varargs）解耦

### 3.3 指令标志（`InstFlags`，高 16 bit）

| 位（值） | 常量名 | 含义 |
| :---: | :--- | :--- |
| `bit 0` (`1`) | `FLAG_WRAP` | 二进制补码回绕（默认确定性语义） |
| `bit 1` (`2`) | `FLAG_NSW` | 承诺无有符号溢出；溢出产生 `poison` |
| `bit 2` (`4`) | `FLAG_NUW` | 承诺无无符号溢出；溢出产生 `poison` |
| `bit 3` (`8`) | `FLAG_OVF` | **溢出即确定性 Trap**（一等 Checked Overflow） |
| `bit 4` (`16`) | `FLAG_HOT` | 高概率热分支提示 |
| `bit 5` (`32`) | `FLAG_COLD` | 低概率冷分支提示（驱动冷块下沉） |
| `bit 6` (`64`) | `FLAG_NOESCAPE` | 栈槽非逃逸标注（驱动 mem2reg / SROA） |
| `bit 7` (`128`) | `FLAG_VOLATILE` | 不可消除/重排的易失访存 |
| `bit 8` (`256`) | `FLAG_NOALIAS` | `OP_PARAM` 指针参数不与其他指针/栈槽别名 |
| `bit 9` (`512`) | `FLAG_READONLY` | `OP_CALL` 被调函数不修改可观测内存 |
| `bit 10` (`1024`) | `FLAG_INVARIANT` | `OP_LOAD` 不变加载（GVN/LICM + Class 6c 别名静检）或 `OP_ASSERT` 循环不变量 |
| `bit 11` (`2048`) | `FLAG_FAST_FP` | 浮点代数重结合允许标志 |
| `bit 12` (`4096`) | `FLAG_CONTRACT` | 允许 FMA 收缩融合 |
| `bit 13` (`8192`) | `FLAG_PRECOND` | `OP_ASSUME`/`OP_ASSERT` 函数入口前提契约 |

---

## 4. 核心操作码表（`@derive(FromRepr, Name) @ffi.repr(UInt8) KirOp`）

| 分类 | Opcode | 助记符 | 编码布局（`ty_extra` / `arg0` / `arg1`） | 语义要点 |
| :--- | :---: | :--- | :--- | :--- |
| **值/常量** | `1` | `param` | `ty` / `param_idx` / `block_id` | 块参数定义（仅允许在块头部） |
| | `2` / `3` | `const.int` / `const.float` | `ty` / `const_idx` / `0` | 整数与 IEEE-754 浮点常量 |
| | `4` / `5` | `poison` / `freeze` | `ty` / `0\|val` / `0` | 单调毒值与确定性冻结（**彻底无 `undef`**） |
| **整数算术** | `10..12` | `add` / `sub` / `mul` | `ty` / `lhs` / `rhs` | 支持 `wrap` / `nsw` / `nuw` / `ovf` |
| | `13..16` | `sdiv` / `udiv` / `srem` / `urem` | `ty` / `lhs` / `rhs` | 除 0 或 `MIN/-1` 确定性 Trap |
| | `17` | `neg` | `ty` / `val` / `0` | 算术取反（`ovf` 下 `MIN` Trap） |
| **位运算** | `20..25` | `and` / `or` / `xor` / `shl` / `lshr` / `ashr` | `ty` / `lhs` / `rhs` | 移位越界默认 `poison`，`ovf` 下 Trap |
| **比较/选择** | `30` / `31` | `icmp` / `select` | `i1, pred(0..9)` / `pool_start, 3` | 10 种有/无符号谓词；无分支条件选择 |
| **类型转换** | `35..37` | `zext` / `sext` / `trunc` | `dst` / `src` / `0` | 严格位宽扩展/截断 |
| **内存/同步** | `40` / `41` | `stack_slot` / `ptr_add` | `ptr<as>` / `bytes\|base` / `align\|off` | 栈槽分配与保持地址空间的字节偏移 |
| | `42` / `43` | `load` / `store` | `val_ty\|void, align` / `ptr` / `0\|val` | 校验对齐与只读（`ptr<flash>` 写静态拒绝） |
| | `44` / `45` | `barrier` / `sym_addr` | `scope(0..4)` / `sym_idx, is_fn` | 作用域内存屏障与全局数据/函数地址 |
| **调用/多值** | `50..52` | `call` / `ret_val` / `call_indirect` | `ret0_ty\|retk_ty` / `arg_pool` | 直接调用、多值提取、函数指针间接调用 |
| **终结指令** | `60..66` | `jmp` / `br` / `switch` / `tailcall` / `ret` / `trap` / `unreachable` | `void` / `arg_pool` | 块参数跳转、热/冷提示、跳转表、保证 O(1) 栈尾调用与多值返回 |
| **浮点** | `70..79`, `85..87` | `fadd/fsub/fmul/fdiv/fneg/fcmp/sitofp/fptosi/fext/ftrunc` + `uitofp/fptoui/bitcast` | `f32\|f64\|i1` / `fcmp_pred` | IEEE-754 标量算术、有序比较、单次舍入有/无符号互转与零开销等宽位重解释 |
| **SIMD** | `80..84` | `v128_splat_i32/add_i32/mul_i32/add_f32/extract_i32` | `v128\|i32` / `lane` | 128-bit 向量运算（NEON / SSE2 / Wasm128） |
| **原子访存** | `90..93` | `atomic_load/store/add/cas` | `i32\|i64, MemOrder(0..4)` | `relaxed..seq_cst` C11 内存序原子操作 |
| **原语与契约** | `96` | `intrin` | `ret_ty, IntrinId` / `arg_start` / `arg_cnt` | **Tier-1 便携语义原语**（位操作/饱和/高半乘/IEEE-754/块内存/SIMD 与密码学） |
| | `97` | `target_op` | `ret_ty, op_sym` / `arg_start` / `arg_cnt` | **Tier-4 架构逃生舱**（直发特定硬件指令，配合 `@target_dispatch`） |
| | `98` / `99` | `assume` / `assert` | `void` / `cond_i1` / `0\|msg_idx` | 形式化前提与可擦除证明义务（驱动 VRP 与 `kova check` 3 档验证） |

---

## 5. 验证不变量（Linear-Time KIR Verifier + 3 档 UB 审计）

1. **基础结构闭合（`--mode=off`）**：非空入口块签名一致、基本块严格闭合（头部仅 `param`、尾部仅终结指令）、Cooper-Harvey-Kennedy 支配树严格 SSA 支配性、类型与块参数全等、地址空间只读与对齐校验。
2. **确定性缺陷猎手（`--mode=bugfind`）**：基于共享 `ir/abstract.taut`（区间 × KnownBits × NonNull × 分支窄化）零误报捕获 7 类确定性 UB，包含除零、空指针解引用、移位越界、栈槽越界、非法内存序与 **Class 6c `load.invariant` 写别名矛盾**。
3. **Fail-Closed 健全验证（`--mode=strict`）**：拒绝未证明的安全义务，并支持 `--smt <dir>` 与 `kova verify-equiv` 导出 64-bit `QF_BV` SMT-LIB2 证明由 Z3 离线复核。

---

## 6. `.kbc` 紧凑二进制线格式（Binary Wire Format v1）

全小端序，体积较文本 `.kir` 缩减 **-42%**，并支持跨 `.kbc` 内存 LTO（`--lto`）：

```text
Header (16 bytes): magic = 0x0043424B ("KBC\0"), version = 1, flags, fn_count
Per Function:      name, cc, sym_flags, param_tys/attrs, ret_tys/attrs, consts, arg_pool, blocks, insts
```

单函数规范切片的 SHA-256 摘要即为内容寻址缓存键（`KMIR`）与同构代码折叠（ICF）键。
