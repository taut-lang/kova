# KIR v0.1 正式规范（Kova Intermediate Representation）

> **版本**：`v0.1`（Phase 1–6 冻结生产规范，对应 `kova 0.7.0`）
> **性质**：规范性设计规格，与 `ir/*.taut` 实现保持 1:1 严格对齐。

---

## 1. 内存与身份模型（16-Byte Flat Arena）

每个函数 `KirFunc` 是一块自包含、线程私有、可批量复用的平坦 Arena：

### 1.1 16 字节定长指令记录（`InstData`）

```taut
pub record InstData {
    op_flags Int32   // [15:0] opcode (u16) | [31:16] InstFlags (u16)
    ty_extra Int32   // [15:0] TypeId (u16) | [31:16] extra (subop / callee / block / align)
    arg0     Int32   // ValId | const_idx | arg_pool_start | slot_size
    arg1     Int32   // ValId | arg_count | align | extra_idx
}
```

- **统一稠密 `ValId`**：指令在 `fn.insts` 中的下标 `i` 即为其 `ValId = i`（`0 <= i < len(fn.insts)`）。
- **块参数一等指令化**：每个基本块 `bb` 占据 `fn.insts` 中的连续切片 `[inst_start .. inst_start + inst_count)`：
  - 前 `param_count` 条指令必须为 `OP_PARAM`（定义该块的 SSA 参数值）；
  - 最后 1 条指令必须为终结指令（`OP_JMP` / `OP_BR` / `OP_SWITCH` / `OP_TAILCALL` / `OP_RET` / `OP_TRAP` / `OP_UNREACHABLE`）；
  - 中间不得出现 `OP_PARAM` 或终结指令。
- **辅助池**：
  - `consts: List[Int64]`：存放 64 位整数常量与 IEEE-754 位模式；
  - `arg_pool: List[Int32]`：存放变长操作数列表（`call` / `tailcall` / `jmp` / `br` / `ret` / `select` / `switch`）；
  - `blocks: List[BlockData]`：每个基本块 16 字节紧凑记录 `{ inst_start, inst_count, param_count, flags }`。

---

## 2. 类型系统（`TypeId`）

| TypeId | 语法名 | 位宽（字节） | 说明 |
| :---: | :--- | :---: | :--- |
| `0` | `void` | 0 | 无返回值指令（`store` / 终结指令等） |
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
| `16` | `v128` | 16 | 128-bit 向量（4×`i32` / 4×`f32`，AArch64 NEON / x86_64 SSE2 / Wasm SIMD128） |

### 模块级全局数据段（`DataKind`）
- `data @name = "...", align A`（`DataKind.Rodata = 0`）：只读常量数据（`.rodata` / `__TEXT,__const` / `.rdata`）
- `data.mut @name = "...", align A`（`DataKind.Data = 1`）：可写已初始化全局数据（`.data` / `__DATA,__data`）
- `bss @name = N, align A`（`DataKind.Bss = 2`）：可写零初始化全局缓冲（`.bss` / RW `__DATA` / Wasm 线性内存零区）

---

## 3. 调用约定（`CallingConv`）与指令标志（`InstFlags`）

### CallingConv
- `0` = `fast`（内部高速多值寄存器调用约定）
- `1` = `c`（目标平台默认 C ABI，由 Layer 0 `Kova-ABI` 降级）
- `2` = `tailcc`（跨架构保证不爆栈尾调用约定）
- `3` = `interrupt`（嵌入式中断处理函数）
- `4` = `stdcall`（Windows x86 Win32 API 被调者清栈调用约定）
- `5` = `win64`（显式 Windows x64 / UEFI 调用约定，支持跨 OS 互调）
- `6` = `sysv`（显式 System V AMD64 调用约定）

### InstFlags（位掩码，高 16 bit）
| 位 | 常量名 | 含义 |
| :---: | :--- | :--- |
| `bit 0` (`1`) | `FLAG_WRAP` | 二进制补码回绕（默认安全确定性语义） |
| `bit 1` (`2`) | `FLAG_NSW` | 承诺无有符号溢出；若溢出产生 `poison` |
| `bit 2` (`4`) | `FLAG_NUW` | 承诺无无符号溢出；若溢出产生 `poison` |
| `bit 3` (`8`) | `FLAG_OVF` | **溢出即确定性 Trap**（一等 Checked Overflow） |
| `bit 4` (`16`) | `FLAG_HOT` | 高概率热分支提示 |
| `bit 5` (`32`) | `FLAG_COLD` | 低概率冷分支提示（驱动冷段拆分 / 抢占慢路径） |
| `bit 6` (`64`) | `FLAG_NOESCAPE` | 栈槽非逃逸标注（驱动 SROA / 帧消除） |
| `bit 7` (`128`) | `FLAG_VOLATILE` | 不可消除/重排的易失内存访问 |

---

## 4. 核心操作码表（KIR v0.1）

| 分类 | Opcode | 助记符 | 编码布局（`ty_extra` / `arg0` / `arg1`） | 语义要点 |
| :--- | :---: | :--- | :--- | :--- |
| **值/常量** | `1` | `param` | `ty` / `arg0=param_idx` / `arg1=block_id` | 块参数定义（仅允许出现在基本块头部） |
| | `2` | `const.int` | `ty` / `arg0=const_idx` / `arg1=0` | 整数常量（按 `ty` 宽度截断） |
| | `4` | `poison` | `ty` / `0` / `0` | 单调传播的延迟 UB 毒值（**彻底无 `undef`**） |
| | `5` | `freeze` | `ty` / `arg0=val` / `0` | 将 `poison` 冻结为确定位模式 `0`，非毒值透传 |
| **整数算术** | `10` | `add` | `ty` / `arg0=lhs` / `arg1=rhs` | 支持 `wrap` / `nsw` / `nuw` / `ovf` |
| | `11` | `sub` | `ty` / `arg0=lhs` / `arg1=rhs` | 支持 `wrap` / `nsw` / `nuw` / `ovf` |
| | `12` | `mul` | `ty` / `arg0=lhs` / `arg1=rhs` | 支持 `wrap` / `nsw` / `nuw` / `ovf` |
| | `13` | `sdiv` | `ty` / `arg0=lhs` / `arg1=rhs` | 除 0 或 `MIN/-1` 确定性 Trap |
| | `14` | `udiv` | `ty` / `arg0=lhs` / `arg1=rhs` | 无符号除；除 0 确定性 Trap |
| | `15` | `srem` | `ty` / `arg0=lhs` / `arg1=rhs` | 有符号取余；除 0 或 `MIN/-1` Trap |
| | `16` | `urem` | `ty` / `arg0=lhs` / `arg1=rhs` | 无符号取余；除 0 Trap |
| | `17` | `neg` | `ty` / `arg0=val` / `0` | 算术取反（`ovf` 下 `MIN` Trap） |
| **位运算** | `20` | `and` | `ty` / `arg0=lhs` / `arg1=rhs` | 按位与 |
| | `21` | `or` | `ty` / `arg0=lhs` / `arg1=rhs` | 按位或 |
| | `22` | `xor` | `ty` / `arg0=lhs` / `arg1=rhs` | 按位异或 |
| | `23` | `shl` | `ty` / `arg0=lhs` / `arg1=rhs` | 移位量越界：默认产生 `poison`，`ovf` 下 Trap |
| | `24` | `lshr` | `ty` / `arg0=lhs` / `arg1=rhs` | 逻辑右移 |
| | `25` | `ashr` | `ty` / `arg0=lhs` / `arg1=rhs` | 算术右移 |
| **比较/选择** | `30` | `icmp` | `ty=i1, extra=pred(0..9)` / `arg0=lhs` / `arg1=rhs` | `eq,ne,slt,sle,sgt,sge,ult,ule,ugt,uge` |
| | `31` | `select` | `ty` / `arg0=pool_start` / `arg1=3` | `arg_pool[start..+3] = [cond, t_val, f_val]` |
| **类型转换** | `35` | `zext` | `ty=dst` / `arg0=src` / `0` | 零扩展（要求 `dst_bits > src_bits`） |
| | `36` | `sext` | `ty=dst` / `arg0=src` / `0` | 符号扩展（要求 `dst_bits > src_bits`） |
| | `37` | `trunc` | `ty=dst` / `arg0=src` / `0` | 截断（要求 `dst_bits < src_bits`） |
| **内存/同步** | `40` | `stack_slot` | `ty=ptr<as>` / `arg0=bytes` / `arg1=align` | 栈槽分配（支持 `noescape` 标志与地址空间） |
| | `41` | `ptr_add` | `ty=ptr<as>` / `arg0=base` / `arg1=byte_off` | 保持地址空间的字节偏移计算 |
| | `42` | `load` | `ty=val_ty, extra=align` / `arg0=ptr` / `0` | 读取内存（校验地址空间对齐与只读/宽度规则） |
| | `43` | `store` | `ty=void, extra=align` / `arg0=ptr` / `arg1=val` | 写入内存（`ptr<flash>` 写操作直接静态拒绝！） |
| | `44` | `barrier` | `ty=void, extra=scope(0..4)` / `0` / `0` | `thread/warp/block/device/system` 作用域屏障 |
| | `45` | `sym_addr` | `ty=ptr<as0>, extra=sym_idx` / `arg0=is_fn(0\|1)` / `0` | 取全局数据段（`arg0=0`）或函数地址（`arg0=1`） |
| **调用/多值** | `50` | `call` | `ty=ret0_ty, extra=callee_fn` / `arg0=arg_start` / `arg1=arg_count` | 调用函数，主结果为第 0 个返回值（无返回则为 `void`） |
| | `51` | `ret_val` | `ty=retk_ty, extra=ret_index` / `arg0=call_inst_id` / `0` | 提取多值返回调用的第 `k` 个返回值 |
| | `52` | `call_indirect` | `ty=ret_ty, extra=arg_count` / `arg0=fn_ptr` / `arg1=arg_start` | 间接函数指针调用（AArch64 `BLR` / x86_64 `CALL rm` / RV32 `JALR` / Xtensa `CALLX8` / Wasm `call_indirect`） |
| **终结指令** | `60` | `jmp` | `ty=void, extra=target_bb` / `arg0=arg_start` / `arg1=arg_count` | 无条件跳转并传递块参数 |
| | `61` | `br` | `ty=void` / `arg0=cond` / `arg1=pool_start` | `arg_pool[start..+6] = [t_bb, t_start, t_cnt, f_bb, f_start, f_cnt]`；支持 `hot`/`cold` |
| | `62` | `switch` | `ty=void, extra=case_count` / `arg0=scrut` / `arg1=pool_start` | `arg_pool[start..] = [def_bb, val0, bb0, ...]`；稠密分支降级为 O(1) PC 相对跳转表 |
| | `63` | `tailcall` | `ty=void, extra=callee_fn` / `arg0=arg_start` / `arg1=arg_count` | **保证零栈增长尾调用**（要求被调函数返回签名与当前函数一致） |
| | `64` | `ret` | `ty=void` / `arg0=arg_start` / `arg1=ret_count` | **多值返回**（`0..N` 个值，类型须与函数返回签名严格一致） |
| | `65` | `trap` | `ty=void` / `arg0=code` / `0` | 确定性异常中止 |
| | `66` | `unreachable` | `ty=void` / `0` / `0` | 不可达终结 |
| **浮点（IEEE-754）** | `70..79` | `fadd/fsub/fmul/fdiv/fneg/fcmp/sitofp/fptosi/fext/ftrunc` | `ty=f32\|f64\|i1` / `extra=fcmp_pred` | 有序比较 `oeq/one/olt/ole/ogt/oge` 与整数/浮点互转 |
| **SIMD（128-bit）** | `80..84` | `v128_splat_i32/add_i32/mul_i32/add_f32/extract_i32` | `ty=v128\|i32` / `extra=lane` | AArch64 NEON 4S / x86_64 SSE2 / Wasm SIMD128 |
| **原子访存** | `90` | `atomic_load` | `ty=i32\|i64, extra=MemOrder(0..4)` / `arg0=ptr` / `0` | `relaxed/acquire/release/acq_rel/seq_cst` 原子读 |
| | `91` | `atomic_store` | `ty=void, extra=MemOrder(0..4)` / `arg0=ptr` / `arg1=val` | 原子写（静态禁止写入只读 `ptr<flash>`） |
| | `92` | `atomic_add` | `ty=i32\|i64, extra=MemOrder(0..4)` / `arg0=ptr` / `arg1=delta` | Fetch-and-Add（AArch64 `LDAXR/STLXR` / x86_64 `LOCK XADD` / RV32A `AMOADD.W`） |
| | `93` | `atomic_cas` | `ty=i32\|i64, extra=MemOrder(0..4)` / `arg0=ptr` / `arg1=pool_start` | `arg_pool[start..+2] = [expected, desired]`，返回旧值（AArch64 LL/SC / x86_64 `LOCK CMPXCHG` / RV32A `LR.W/SC.W` / Xtensa `S32C1I`） |

---

## 5. 验证不变量（Linear-Time KIR Verifier）

线性时间验证器在单遍或两遍平坦扫描内强制验证：
1. **函数非空**：每个函数至少包含入口块 `bb0`，且 `bb0` 的参数类型列表与函数签名完全一致。
2. **基本块结构闭合**：每块仅头部含 `param`，仅尾部含终结指令；连续切片严密无空洞无越界。
3. **严格 SSA 支配性（含循环安全）**：
   - 计算精确支配树（Cooper-Harvey-Kennedy 迭代支配算法，O(N) 级快速收敛）；
   - 指令 `i`（位于块 `b`）引用的任意操作数 `v`（位于块 `def_b`），必须满足：`def_b` 严格支配 `b`，或 `def_b == b && v < i`。
4. **类型与块参数全等检查**：
   - 二元操作两侧类型一致；`br`/`select` 条件必须为 `i1`；`zext`/`sext`/`trunc` 位宽方向合法；
   - `jmp`/`br` 跳转实参数量与类型必须与目标块 `param` 列表逐一全等；
   - `call`/`tailcall` 实参必须与被调函数签名一致；`tailcall`/`ret` 返回类型与当前函数签名全等；
   - `store` 不允许写入只读地址空间 `ptr<flash>`；`load`/`store` 针对 `ptr<iram>` 校验 4 字节对齐约束。

---

## 6. `.kbc` 紧凑二进制线格式（Binary Wire Format v1）

全小端序（Little-Endian），面向极速加载与内容寻址缓存（SHA-256）：

```text
Header (16 bytes):
  magic:    u32 = 0x0043424B ("KBC\0")
  version:  u32 = 1
  flags:    u32 = 0
  fn_count: u32

Per Function (repeated fn_count times):
  name_len: u32, name_utf8: [u8; name_len]
  cc:       u32
  n_params: u32, param_tys: [u16; n_params]
  n_rets:   u32, ret_tys:   [u16; n_rets]
  n_consts: u32, consts:    [i64; n_consts]
  n_pool:   u32, arg_pool:  [i32; n_pool]
  n_blocks: u32, blocks:    [(i32, i32, i32, i32); n_blocks]
  n_insts:  u32, insts:     [(i32, i32, i32, i32); n_insts]
```

任何单个函数的字节切片直接做 SHA-256 即得到规范的**函数内容哈希（Canonical Content Hash）**，用于增量编译缓存与跨函数同构折叠（ICF）。
