# 08. 零配置跨平台编译与内置增量链接（`kova-link` + `.kplat`）

**跨平台编译（Cross-Compilation）在 Kova 中不是选装插件，而是第一公民架构刚需。**

在传统 LLVM / Clang / GCC / Rust 工具链中，即使编译器内置了目标后端，跨平台构建依然痛苦不堪：缺 `lld`/`ld64`/`link.exe`、缺几百 MB 的 Linux sysroot、缺 Windows MSVC `.lib`、缺 macOS SDK `.tbd` 与签名、缺每个架构单独预编译的 `libclang_rt.builtins.a`（`compiler-rt`）、缺晦涩的嵌入式 `.ld` 链接脚本。

Kova 通过 **「`.ktpk`（架构包）× `.kplat`（平台桩包）正交分离 + 内置高速增量链接器 `kova-link` + 按需即时编译 `kova-builtins.kbc`」** 四件套，让开发者在任意宿主机（macOS / Linux / Windows）上只凭一个 `--target` 参数，即可零外部工具链、毫秒级增量交叉编译到全平台。

---

## 一、正交双包解耦：`.ktpk`（硬件架构）× `.kplat`（OS / 板级平台）

为避免 `Arch × OS × ABI × Board` 组合爆炸，Kova 将交叉编译依赖拆成两个极轻量的正交包：

```bash
# 同一份标准 kova 二进制，在 macOS / Linux / Windows 宿主机上开箱即用：
kova build --target x86_64-linux-gnu.2.17   app.kir -o app        # 精确锁定旧版 glibc ABI
kova build --target x86_64-windows-msvc     app.kir -o app.exe    # 零 MSVC 安装产出原生 PE
kova build --target aarch64-macos           app.kir -o app        # 含内置 Mach-O ad-hoc 签名
kova build --target wasm32-wasi             app.kir -o app.wasm   # 零外链工具链
kova build --target xtensa-esp32s3-bare     app.kir -o app.bin    # 树外 ESP32 硬件包 + 内存布局
```

### 1. Architecture Pack（`.ktpk`）— 纯硬件与 ABI 描述（100% 宿主机无关）
负责 ISA 指令编码、寄存器模型、调用约定 `.kabi`、合法化能力与 KISLE 选指规则（详述见 [03-target-pack-and-hardware.md](03-target-pack-and-hardware.md)）。

### 2. Platform / Sysroot Pack（`.kplat`）— 极简符号桩与内存布局（KB 级，告别 GB 级 SDK）
绝不打包庞大的整套操作系统头文件与完整二进制库，只打包**链接所需的最小符号桩（Stubs）与目标格式元数据**：

| 目标平台 | `.kplat` 内部内容（典型体积） | 解决的痛点 |
| :--- | :--- | :--- |
| **Linux (`linux-gnu` / `linux-musl`)** | 借鉴 Zig 的精简 **glibc 版本化符号桩表**（支持指定 `glibc 2.17/2.28/2.31` 任意基线，仅 ~200 KB）+ 可选静态 `musl` 运行时 KIR/归档 | 告别 Docker 与 500 MB Sysroot；在 macOS/Windows 上一键产出兼容老旧发行版的 Linux 二进制 |
| **Windows (`windows-msvc` / `gnu`)** | 精简标准 Win32 / UCRT `.def` 导入符号桩（`kernel32`, `ws2_32`, `bcrypt`, `ntdll`, `ucrtbase` 等） | 无需安装 Visual Studio / Windows SDK 即可在 Linux/macOS 上原生交叉生成 `.exe` / `.dll` / `.lib` |
| **macOS / iOS (`macos` / `ios`)** | 精简文本符号桩 `.tbd`（`libSystem.tbd` 及系统框架桩）+ 最低版本与段布局规则 | 在 Linux / Windows CI 上直接交叉编译 Mach-O，并由 `kova-link` 完成 **ad-hoc 代码签名**（Apple Silicon 可直接运行） |
| **嵌入式 / 裸机 (`esp32s3`, `stm32f4`, `rp2040`)** | **声明式板级内存布局表**（`FLASH` / `IRAM` / `DRAM` / `SRAM` 基址、长度、权限、中断向量表与入口点） | 替代晦涩易错的手写 GNU `.ld` 脚本；与 KIR `addrspace` 端到端强类型绑定 |
| **WebAssembly (`wasm32/64`)** | WASI / Freestanding 导入导出契约 | 零外部工具链、零 Binaryen 强依赖 |

---

## 二、Layer 4.5：`kova-link`（内存直通高速增量链接器）

即使代码生成做到 20 ms，如果每次保存都要 fork 外部 `clang` + `ld64`/`lld`/`link.exe` 落盘再重读，增量开发延迟依然会被拉长到 200~500 ms，且彻底破坏跨平台零依赖承诺。

`kova-link` 作为 Kova 原生内建链接层，与 Layer 4 Emitter 共享同一套平坦 Arena、符号表与重定位结构：

1. **内存直通（Zero-Disk-Roundtrip）**：
   每个并发编译线程产出的机器码切片（`CodeChunk`）与重定位记录直接驻留内存交给 `kova-link`，无需写临时 `.o` 文件再二次解析。
2. **函数级增量修补链接（Incremental Slot Patching）**：
   - 借鉴 Zig 增量链接与 Mold 并行重定位思想：开发期输出产物按函数槽位（带轻量 Padding）与可热更新 GOT/重定位表排布；
   - 配合 SHA-256 函数级内容寻址缓存，修改 1 个函数时只重编该函数并原地覆盖对应字节与重定位项，端到端 `edit -> compile -> link -> run` 压进 **< 50 ms**。
3. **默认激进体积裁剪（GC-Sections + ICF）**：
   - 按单个函数与单个只读常量（`.rodata`）粒度构建可达性图，未引用的运行时符号、死函数与未启用子系统（如 Taut 单线程程序中的 M:N 调度器与 `pthread`）自动裁净至 **0 字节**；
   - 结合函数级内容哈希实现跨模块同构代码折叠（ICF），保障桌面 30 KB 级产物、MCU 64 KB Flash 与 < 80 KB Wasm 体积。
4. **全格式原生写入器（Multi-Format Native Writers）**：
   - **ELF**（Linux / Android / FreeBSD / RISC-V & Xtensa & ARM MCU，含段压缩与 `.bin`/`.hex` 固件直出）
   - **Mach-O**（macOS / iOS，含 LC_CODE_SIGNATURE 内置 SHA-256 ad-hoc 签名）
   - **PE / COFF**（Windows x86_64 / arm64，原生读写 `.exe`/`.dll`/`.lib` 导入库与增量 PDB/CodeView 调试信息）
   - **Wasm**（Wasm32 / Wasm64，含自定义段与导出保活）
5. **与外部工具链兼容**：
   支持随时导出标准 `.o` / `.a` / `.dylib` / `.dll` / `.so`，无缝融入现有 CMake / Cargo / Bazel / ESP-IDF 工程。

---

## 三、按需即时编译的内置基础库：`kova-builtins.kbc`（消灭 `compiler-rt` 地狱）

传统跨平台编译最大的隐形雷区之一，是每个架构都需要预编译一套独立的 `libclang_rt.builtins-<arch>.a`（用于软浮点、`i64`/`i128` 乘除、位运算、`memcpy`/`memset`）。

Kova 采用**单一便携 KIR 源 + 按需即时编译缓存**：
- Kova 核心自带一份极精简的 **`kova-builtins.kbc`**（用标准便携 KIR 编写并经形式化/差分验证的软浮点 IEEE-754、`i64/i128` 算术、`memcpy`/`memset`/`memmove` 实现）。
- 当 Layer 2 Core Legalizer 发现当前 Target Pack（例如无 FPU 且无硬件除法的 `cortex-m0`、`riscv32i` 或 `xtensa-esp8266`）需要 `__divsi3` 或 `__addsf3` 时：
  - Kova 直接从 `kova-builtins.kbc` 拉出对应函数，用当前 Target Pack 即时编译（并进入 SHA-256 全局缓存），经 `kova-link` 内存直通并入最终产物！
- **结果**：任何新发明的芯片或树外 `.ktpk`，**从诞生第一秒起就自动拥有 100% 完整的 `i64`/`i128`/软浮点/内存操作跨平台编译能力，零外部 `compiler-rt` 依赖**！

---

## 四、跨平台链接外部 C 代码时的清晰边界

现实世界中，部分前端在交叉编译时仍可能携带少量 C11 源文件或链接第三方静态 C 库（注：Kova 本体在 `v1.3.4` 已实现 100% 纯 Taut 零 C 胶水）：

1. **链接预编译第三方 `.a`/`.lib`/`.so`/`.dylib`**：`kova-link` 原生支持按目标格式解析并参与链接。
2. **源码级薄 C 运行时（如 `taut-rt-src/c/`）的跨平台演进路径**：
   - **短期务实路线**：Kova 专注自身边界，不强行内置完整 Clang/C++ 前端（严防重蹈 LLVM 臃肿覆辙！）；若调用方有少量 C 胶水文件，可通过外部 C 前端（或未来的轻量 C-to-KIR 独立桥接工具）预降级为平台无关/平台参数化的 `.kbc` 归档，交由 Kova 全平台统一编译链接。
   - **中长期理想路线（以 Taut 为标杆）**：借助 Kova 提供的 `.kplat` OS 符号桩 + `Kova-ABI` 精确 `@repr(C)` / 位域 / 双向 FFI + `kova-builtins.kbc`，语言运行时可逐步用纯源码（如纯 Taut + `@ffi` 系统调用）替代 C11 胶水，最终实现**真正 0 C 编译器依赖的一键全平台交叉编译**！
