#!/usr/bin/env python3
"""Wave 15A Live Native Interop Verification (K3, K4, K5, K9, K11/P5).

Runs real host C / Apple ld64 / Clang `preserve_all` + `preserve_most` / `backtrace(3)` /
`libkova` FFI execution tests against freshly compiled Kova artifacts:
  1. K11 + P5: Live Clang `__attribute__((preserve_all))` & `__attribute__((preserve_most))`
     callees clobbering `x0..x8` + `v0..v7` (ARM64) / caller-saved regs (x86_64) via inline
     asm, called from a Kova function holding live GPR & FP state across both calls (-O0 & -O2).
  2. K5 (macOS ARM64): Live `backtrace(3)` across 3 nested Kova frames (`f1 -> f2 -> f3 -> C`),
     verifying all 3 symbols appear in the real stack trace AND `llvm-objdump --unwind-info`
     shows native Apple ARM64 compact unwind (`0x04000000` / `0x04000001`, NOT DWARF fallback).
  3. K3 + K4 (macOS): Live Apple `ld64 -dead_strip` linking a Kova `.o` with `OP_SYM_ADDR`
     local fn ptr, dead unused function, pure rodata, AND relocatable rodata (function pointer
     table), asserting 0 text-relocation errors, `SUBSECTIONS_VIA_SYMBOLS` flag, `__DATA_CONST`,
     and exact runtime output.
  4. K9 (optional `--libkova`): Live `ctypes` call to `kova_compile_kbc_mem` triggering IR
     verify failure (`rc == -3`), asserting `kova_last_error()` returns clean printable ASCII
     containing `"ir verify failed"` and the failing function name.
"""

import argparse
import ctypes
import os
import platform
import shutil
import subprocess
import sys
import tempfile


def run_cmd(cmd, *, cwd=None):
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError(
            f"Command failed ({p.returncode}): {' '.join(cmd)}\n"
            f"STDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}"
        )
    return p


def host_target():
    sysname = platform.system()
    mach = platform.machine().lower()
    if sysname == "Darwin":
        return "aarch64" if mach in ("arm64", "aarch64") else "x86_64-macos"
    if sysname == "Linux":
        return "aarch64-linux" if mach in ("arm64", "aarch64") else "x86_64-linux"
    raise RuntimeError(f"Unsupported host platform: {sysname}/{mach}")


def test_k11_clang_preserve_interop(kova: str, tmp: str, tgt: str):
    is_a64 = tgt in ("aarch64", "aarch64-linux")
    kir = """module "w15a_live_k11"
extern fn @c_pall_clobber(i64, f64) -> (i64) cc(c) preserve(all)
extern fn @c_pmost_clobber(i64) -> (i64) cc(c) preserve(most)

fn @kova_k11_entry(i64, i64, i64, i64, f64, f64, f64, f64) -> (i64) cc(c) {
entry(i64 %a, i64 %b, i64 %c, i64 %d, f64 %f0, f64 %f1, f64 %f2, f64 %f3):
    %g0 = add.wrap.i64 %a, %b
    %g1 = add.wrap.i64 %c, %d
    %g2 = xor.i64 %a, %c
    %g3 = xor.i64 %b, %d
    %g4 = sub.wrap.i64 %g0, %g2
    %g5 = add.wrap.i64 %g1, %g3
    %g6 = add.wrap.i64 %g4, %a
    %g7 = add.wrap.i64 %g5, %b
    %fp4 = fadd.f64 %f0, %f1
    %fp5 = fadd.f64 %f2, %f3
    %fp6 = fsub.f64 %fp4, %f2
    %fp7 = fadd.f64 %fp5, %f0
    %r1 = call.i64 @c_pall_clobber(%g0, %fp4)
    %r2 = call.i64 @c_pmost_clobber(%g1)
    %fs0 = fadd.f64 %f0, %f1
    %fs1 = fadd.f64 %f2, %f3
    %fs2 = fadd.f64 %fp4, %fp5
    %fs3 = fadd.f64 %fp6, %fp7
    %fsa = fadd.f64 %fs0, %fs1
    %fsb = fadd.f64 %fs2, %fs3
    %fst = fadd.f64 %fsa, %fsb
    %fi = fptosi.i64 %fst
    %s0 = add.wrap.i64 %g0, %g1
    %s1 = add.wrap.i64 %g2, %g3
    %s2 = add.wrap.i64 %g4, %g5
    %s3 = add.wrap.i64 %g6, %g7
    %sa = add.wrap.i64 %s0, %s1
    %sb = add.wrap.i64 %s2, %s3
    %st = add.wrap.i64 %sa, %sb
    %sc = add.wrap.i64 %st, %r1
    %sd = add.wrap.i64 %sc, %r2
    %out = add.wrap.i64 %sd, %fi
    ret %out
}
"""
    if is_a64:
        clobber_pall = """
    __asm__ volatile(
        "mov x2, #0x1111\\n"
        "mov x3, #0x2222\\n"
        "mov x4, #0x3333\\n"
        "mov x5, #0x4444\\n"
        "mov x6, #0x5555\\n"
        "mov x7, #0x6666\\n"
        "mov x8, #0x7777\\n"
        "fmov d1, #1.0\\n"
        "fmov d2, #2.0\\n"
        "fmov d3, #3.0\\n"
        "fmov d4, #4.0\\n"
        "fmov d5, #5.0\\n"
        "fmov d6, #6.0\\n"
        "fmov d7, #7.0\\n"
        ::: "x2","x3","x4","x5","x6","x7","x8",
            "v1","v2","v3","v4","v5","v6","v7"
    );
"""
        clobber_pmost = """
    __asm__ volatile(
        "mov x1, #0xaaaa\\n"
        "mov x2, #0xbbbb\\n"
        "mov x8, #0xcccc\\n"
        "fmov d0, #9.0\\n"
        "fmov d7, #8.0\\n"
        "fmov d16, #7.0\\n"
        ::: "x1","x2","x8","v0","v7","v16"
    );
"""
    else:
        clobber_pall = """
    __asm__ volatile("mov $0x1111, %%r11" ::: "r11");
"""
        clobber_pmost = """
    __asm__ volatile("pxor %%xmm0, %%xmm0\\npxor %%xmm7, %%xmm7" ::: "xmm0","xmm7");
"""

    c_src = f"""#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

__attribute__((preserve_all, noinline))
int64_t c_pall_clobber(int64_t x, double y) {{
{clobber_pall}
    return x + (int64_t)y + 7;
}}

__attribute__((preserve_most, noinline))
int64_t c_pmost_clobber(int64_t x) {{
{clobber_pmost}
    return x + 13;
}}

extern int64_t kova_k11_entry(
    int64_t a, int64_t b, int64_t c, int64_t d,
    double f0, double f1, double f2, double f3
);

int main(void) {{
    int64_t a = 10, b = 20, c = 30, d = 40;
    double f0 = 1.0, f1 = 2.0, f2 = 3.0, f3 = 4.0;
    int64_t g0 = a + b, g1 = c + d, g2 = a ^ c, g3 = b ^ d;
    int64_t g4 = g0 - g2, g5 = g1 + g3, g6 = g4 + a, g7 = g5 + b;
    double fp4 = f0 + f1, fp5 = f2 + f3, fp6 = fp4 - f2, fp7 = fp5 + f0;
    int64_t r1 = g0 + (int64_t)fp4 + 7;
    int64_t r2 = g1 + 13;
    int64_t fi = (int64_t)((f0 + f1) + (f2 + f3) + (fp4 + fp5) + (fp6 + fp7));
    int64_t exp = g0 + g1 + g2 + g3 + g4 + g5 + g6 + g7 + r1 + r2 + fi;
    int64_t got = kova_k11_entry(a, b, c, d, f0, f1, f2, f3);
    if (got != exp) {{
        fprintf(stderr, "K11 MISMATCH: got=%lld exp=%lld\\n", (long long)got, (long long)exp);
        return 1;
    }}
    printf("K11 PASS (%lld)\\n", (long long)got);
    return 0;
}}
"""
    kir_path = os.path.join(tmp, "k11.kir")
    c_path = os.path.join(tmp, "k11.c")
    with open(kir_path, "w", encoding="utf-8") as f:
        f.write(kir)
    with open(c_path, "w", encoding="utf-8") as f:
        f.write(c_src)

    cc = shutil.which("clang") or shutil.which("cc")
    for opt_flag in ("-O0", "-O2"):
        obj_path = os.path.join(tmp, f"k11_{opt_flag[1:]}.o")
        bin_path = os.path.join(tmp, f"k11_{opt_flag[1:]}")
        run_cmd([kova, "compile", kir_path, tgt, obj_path, opt_flag])
        run_cmd([cc, "-O2", c_path, obj_path, "-o", bin_path])
        out = run_cmd([bin_path]).stdout.strip()
        assert "K11 PASS" in out, out
    print(f"  [K11/P5] Live Clang preserve_all + preserve_most interop (-O0/-O2) PASS")


def test_k5_k3_k4_macos(kova: str, tmp: str, tgt: str):
    if platform.system() != "Darwin":
        print("  [K3/K4/K5] Skipped macOS-specific ld64/backtrace checks on non-Darwin host")
        return

    # 1. K5: Live `backtrace(3)` across 3 nested Kova frames (separate TUs so -O2 keeps all 3 real frames!)
    kir_bt1 = """module "w15a_bt1"
extern fn @kova_bt_f2(i64) -> (i64) cc(c)
fn @kova_bt_leaf(i64) -> (i64) cc(c) {
entry(i64 %x):
    %c1 = const.i64 1
    %r = add.wrap.i64 %x, %c1
    ret %r
}
fn @kova_bt_f1(i64) -> (i64) cc(c) {
entry(i64 %x):
    %r = call.i64 @kova_bt_f2(%x)
    %l = call.i64 @kova_bt_leaf(%r)
    ret %l
}
"""
    kir_bt2 = """module "w15a_bt2"
extern fn @kova_bt_f3(i64) -> (i64) cc(c)
fn @kova_bt_f2(i64) -> (i64) cc(c) {
entry(i64 %x):
    %c2 = const.i64 2
    %y = add.wrap.i64 %x, %c2
    %r = call.i64 @kova_bt_f3(%y)
    %out = add.wrap.i64 %r, %x
    ret %out
}
"""
    kir_bt3 = """module "w15a_bt3"
extern fn @c_check_backtrace(i64) -> (i64) cc(c)
fn @kova_bt_f3(i64) -> (i64) cc(c) {
entry(i64 %x):
    %c3 = const.i64 3
    %y = add.wrap.i64 %x, %c3
    %r = call.i64 @c_check_backtrace(%y)
    %out = add.wrap.i64 %r, %x
    ret %out
}
"""
    c_bt = """#include <execinfo.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern int64_t kova_bt_f1(int64_t x);

int64_t c_check_backtrace(int64_t x) {
    void* frames[32];
    int n = backtrace(frames, 32);
    char** syms = backtrace_symbols(frames, n);
    int seen_f1 = 0, seen_f2 = 0, seen_f3 = 0;
    for (int i = 0; i < n; i++) {
        if (strstr(syms[i], "kova_bt_f1")) seen_f1 = 1;
        if (strstr(syms[i], "kova_bt_f2")) seen_f2 = 1;
        if (strstr(syms[i], "kova_bt_f3")) seen_f3 = 1;
    }
    free(syms);
    if (!seen_f1 || !seen_f2 || !seen_f3) {
        fprintf(stderr, "K5 BACKTRACE MISSING FRAMES: n=%d f1=%d f2=%d f3=%d\\n", n, seen_f1, seen_f2, seen_f3);
        exit(2);
    }
    return x + 100;
}

int main(void) {
    int64_t got = kova_bt_f1(10);
    // f1(10) -> f2(10) -> f3(12) -> c(15)=115 -> f3=127 -> f2=137 -> leaf(137)=138
    if (got != 138) {
        fprintf(stderr, "K5 VALUE MISMATCH: got=%lld exp=138\\n", (long long)got);
        return 1;
    }
    printf("K5 BACKTRACE PASS (%lld)\\n", (long long)got);
    return 0;
}
"""
    bt_c = os.path.join(tmp, "k5_bt.c")
    bt_objs = []
    for idx, ksrc in enumerate((kir_bt1, kir_bt2, kir_bt3), start=1):
        kp = os.path.join(tmp, f"k5_bt{idx}.kir")
        op = os.path.join(tmp, f"k5_bt{idx}.o")
        with open(kp, "w", encoding="utf-8") as f:
            f.write(ksrc)
        run_cmd([kova, "compile", kp, tgt, op, "-O2"])
        bt_objs.append(op)
    bt_bin = os.path.join(tmp, "k5_bt_bin")
    with open(bt_c, "w", encoding="utf-8") as f:
        f.write(c_bt)
    if tgt == "aarch64":
        uw1 = run_cmd(["xcrun", "llvm-objdump", "--unwind-info", bt_objs[0]]).stdout
        assert "0x040000" in uw1, f"Expected native ARM64 MODE_FRAME compact unwind:\n{uw1}"
        assert "0x020000" in uw1, f"Expected native ARM64 MODE_FRAMELESS compact unwind:\n{uw1}"
        uw2 = run_cmd(["xcrun", "llvm-objdump", "--unwind-info", bt_objs[1]]).stdout
        assert "0x040000" in uw2, f"Expected native ARM64 MODE_FRAME compact unwind in bt2:\n{uw2}"
    run_cmd(["cc", "-O2", bt_c, *bt_objs, "-o", bt_bin])
    out = run_cmd([bt_bin]).stdout.strip()
    assert "K5 BACKTRACE PASS" in out, out
    print("  [K5] Live macOS backtrace(3) (3 nested Kova frames) + native compact unwind PASS")

    # 2. K3 + K4: Apple ld64 `-dead_strip` + `SUBSECTIONS_VIA_SYMBOLS` + `__DATA_CONST,__const`
    kir_k34 = """module "w15a_k34"
data @pure_const = "KOVA\x00", align 1
data @fn_vtable = "\x00\x00\x00\x00\x00\x00\x00\x00", align 8, reloc 0 @live_target

fn @dead_unused_fn(i64) -> (i64) cc(c) {
entry(i64 %x):
    %c999 = const.i64 999
    %r = mul.wrap.i64 %x, %c999
    ret %r
}
fn @live_target(i64) -> (i64) cc(c) {
entry(i64 %x):
    %c7 = const.i64 7
    %r = add.wrap.i64 %x, %c7
    ret %r
}
fn @kova_k34_entry(i64) -> (i64) cc(c) {
entry(i64 %x):
    %tp = sym_addr.ptr<as0> @fn_vtable
    %fp = load.ptr<as0> %tp, align 8
    %r1 = call_indirect.i64 %fp(%x)
    %fp2 = sym_addr.ptr<as0> @live_target
    %r2 = call_indirect.i64 %fp2(%r1)
    %sp = sym_addr.ptr<as0> @pure_const
    %b0 = load.i8 %sp, align 1
    %z0 = zext.i64 %b0
    %out = add.wrap.i64 %r2, %z0
    ret %out
}
"""
    c_k34 = """#include <stdint.h>
#include <stdio.h>
extern int64_t kova_k34_entry(int64_t x);
int main(void) {
    int64_t got = kova_k34_entry(10);
    // live_target(10)=17 -> live_target(17)=24 -> + 'K'(75) = 99
    if (got != 99) {
        fprintf(stderr, "K3/K4 MISMATCH: got=%lld exp=99\\n", (long long)got);
        return 1;
    }
    printf("K3+K4 PASS (%lld)\\n", (long long)got);
    return 0;
}
"""
    k34_kir = os.path.join(tmp, "k34.kir")
    k34_c = os.path.join(tmp, "k34.c")
    k34_o = os.path.join(tmp, "k34.o")
    k34_bin = os.path.join(tmp, "k34_bin")
    with open(k34_kir, "w", encoding="utf-8") as f:
        f.write(kir_k34)
    with open(k34_c, "w", encoding="utf-8") as f:
        f.write(c_k34)
    run_cmd([kova, "compile", k34_kir, tgt, k34_o, "-O2"])
    hv = run_cmd(["xcrun", "otool", "-hv", k34_o]).stdout
    assert "SUBSECTIONS_VIA_SYMBOLS" in hv, f"Missing SUBSECTIONS_VIA_SYMBOLS:\n{hv}"
    ol = run_cmd(["xcrun", "otool", "-l", k34_o]).stdout
    assert "__DATA_CONST" in ol, f"Missing __DATA_CONST segment:\n{ol}"
    run_cmd(["cc", "-O2", "-Wl,-dead_strip", k34_c, k34_o, "-o", k34_bin])
    nm_out = run_cmd(["xcrun", "nm", k34_bin]).stdout
    assert "dead_unused_fn" not in nm_out, f"ld64 -dead_strip failed to strip dead_unused_fn:\n{nm_out}"
    out = run_cmd([k34_bin]).stdout.strip()
    assert "K3+K4 PASS" in out, out
    print("  [K3+K4] Apple ld64 -dead_strip + SUBSECTIONS_VIA_SYMBOLS + __DATA_CONST,__const PASS")


def test_linux_dlopen_tls(kova: str, tmp: str, tgt: str):
    if platform.system() != "Linux" or tgt not in ("x86_64-linux", "aarch64-linux"):
        print("  [TLS-dlopen] Skipped Linux dlopen() .so TLS check on non-Linux host")
        return

    is_a64 = tgt == "aarch64-linux"
    model = "TLSDESC" if is_a64 else "TLSGD"

    # 8,192-byte .tdata TLS buffer (>5x glibc's ~1,664B static TLS surplus!) + live GPR/FP/NZCV across TLS calls
    # + leaf-looking TLS getter returning pointer in `x0`/`rax` directly.
    big_tls_payload = (
        r"\x11\x00\x00\x00\x00\x00\x00\x00"
        + ("A" * (8192 - 16))
        + r"\x22\x00\x00\x00\x00\x00\x00\x00"
    )
    kir = f"""module "linux_dlopen_tls"
tls @big_tls_buf = "{big_tls_payload}", align 16
tls @tls_counter = "\\x2a\\x00\\x00\\x00\\x00\\x00\\x00\\x00", align 8

fn @kova_tls_leaf_ptr() -> (ptr<as0>) cc(c) {{
entry():
    %p = sym_addr.ptr<as0> @tls_counter
    ret %p
}}

fn @kova_tls_work(i64, i64, i64, f64, f64) -> (i64) cc(c) {{
entry(i64 %tid, i64 %a, i64 %b, f64 %f0, f64 %f1):
    %lt = icmp.slt %a, %b
    %g0 = add.wrap.i64 %a, %b
    %g1 = xor.i64 %tid, %a
    %fs0 = fadd.f64 %f0, %f1
    %pbuf = sym_addr.ptr<as0> @big_tls_buf
    %head = load.i64 %pbuf, align 8
    %off_end = const.i64 8184
    %pend = ptr_add.ptr<as0> %pbuf, %off_end
    %tail = load.i64 %pend, align 8
    %bonus = select.i64 %lt, %a, %b
    %nhead = add.wrap.i64 %head, %tid
    %ntail = add.wrap.i64 %tail, %g0
    store %pbuf, %nhead, align 8
    store %pend, %ntail, align 8
    %pcnt = sym_addr.ptr<as0> @tls_counter
    %cnt = load.i64 %pcnt, align 8
    %ncnt = add.wrap.i64 %cnt, %tid
    store %pcnt, %ncnt, align 8
    %fs1 = fadd.f64 %fs0, %f1
    %fi = fptosi.i64 %fs1
    %s0 = add.wrap.i64 %nhead, %ntail
    %s1 = add.wrap.i64 %s0, %ncnt
    %s2 = add.wrap.i64 %s1, %g1
    %s3 = add.wrap.i64 %s2, %bonus
    %out = add.wrap.i64 %s3, %fi
    ret %out
}}
"""
    c_host = r"""#include <dlfcn.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

typedef int64_t* (*tls_leaf_ptr_fn)(void);
typedef int64_t (*tls_work_fn)(int64_t tid, int64_t a, int64_t b, double f0, double f1);

typedef struct {
    tls_leaf_ptr_fn leaf_ptr;
    tls_work_fn fn;
    int64_t tid;
    int64_t a;
    int64_t b;
    double f0;
    double f1;
    int ok;
} WorkerArg;

static int64_t expected_step(int64_t step, int64_t tid, int64_t a, int64_t b, double f0, double f1) {
    int64_t g0 = a + b;
    int64_t g1 = tid ^ a;
    int64_t bonus = (a < b) ? a : b;
    int64_t head = 0x11 + step * tid;
    int64_t tail = 0x22 + step * g0;
    int64_t cnt = 0x2a + step * tid;
    int64_t fi = (int64_t)((f0 + f1) + f1);
    return head + tail + cnt + g1 + bonus + fi;
}

static void* worker(void* raw) {
    WorkerArg* w = (WorkerArg*)raw;
    w->ok = 0;
    int64_t* pcnt = w->leaf_ptr();
    if (!pcnt || *pcnt != 0x2a) {
        fprintf(stderr, "TLS leaf_ptr tid=%lld init mismatch: ptr=%p val=%lld\n",
                (long long)w->tid, (void*)pcnt, pcnt ? (long long)*pcnt : -1LL);
        return NULL;
    }
    for (int64_t step = 1; step <= 4; step++) {
        int64_t got = w->fn(w->tid, w->a, w->b, w->f0, w->f1);
        int64_t exp = expected_step(step, w->tid, w->a, w->b, w->f0, w->f1);
        if (got != exp) {
            fprintf(stderr, "TLS tid=%lld step=%lld mismatch: got=%lld exp=%lld\n",
                    (long long)w->tid, (long long)step, (long long)got, (long long)exp);
            return NULL;
        }
        if (*pcnt != 0x2a + step * w->tid) {
            fprintf(stderr, "TLS leaf_ptr tid=%lld step=%lld cnt mismatch: got=%lld\n",
                    (long long)w->tid, (long long)step, (long long)*pcnt);
            return NULL;
        }
        usleep(2000);
    }
    w->ok = 1;
    return NULL;
}

int main(int argc, char** argv) {
    if (argc < 2) return 2;
    void* handle = dlopen(argv[1], RTLD_NOW);
    if (!handle) {
        fprintf(stderr, "dlopen(%s) failed: %s\n", argv[1], dlerror());
        return 3;
    }
    tls_leaf_ptr_fn leaf_ptr = (tls_leaf_ptr_fn)dlsym(handle, "kova_tls_leaf_ptr");
    tls_work_fn fn = (tls_work_fn)dlsym(handle, "kova_tls_work");
    if (!leaf_ptr || !fn) {
        fprintf(stderr, "dlsym failed: %s\n", dlerror());
        dlclose(handle);
        return 4;
    }
    pthread_t t1, t2;
    WorkerArg a1 = { leaf_ptr, fn, 100, 7, 13, 1.5, 2.25, 0 };
    WorkerArg a2 = { leaf_ptr, fn, 700, 31, 19, 5.5, 3.25, 0 };
    if (pthread_create(&t1, NULL, worker, &a1) != 0) return 5;
    if (pthread_create(&t2, NULL, worker, &a2) != 0) return 6;
    pthread_join(t1, NULL);
    pthread_join(t2, NULL);
    if (!a1.ok || !a2.ok) {
        dlclose(handle);
        return 7;
    }
    if (dlclose(handle) != 0) {
        fprintf(stderr, "dlclose failed: %s\n", dlerror());
        return 8;
    }
    printf("TLS DLOPEN 8KB 2-THREAD PASS!\n");
    return 0;
}
"""
    c_exe = r"""#include <stdint.h>
#include <stdio.h>
extern int64_t* kova_tls_leaf_ptr(void);
extern int64_t kova_tls_work(int64_t tid, int64_t a, int64_t b, double f0, double f1);
int main(void) {
    int64_t* p = kova_tls_leaf_ptr();
    if (!p || *p != 0x2a) {
        fprintf(stderr, "TLS-LE exe leaf_ptr init mismatch\n");
        return 1;
    }
    int64_t got = kova_tls_work(5, 11, 22, 3.0, 4.0);
    int64_t exp = (0x11 + 5) + (0x22 + 33) + (0x2a + 5) + (5 ^ 11) + 11 + (int64_t)(3.0 + 4.0 + 4.0);
    if (got != exp || *p != 0x2a + 5) {
        fprintf(stderr, "TLS-LE exe mismatch: got=%lld exp=%lld cnt=%lld\n",
                (long long)got, (long long)exp, (long long)*p);
        return 1;
    }
    printf("TLS-LE EXE RELAX PASS (%lld)\n", (long long)got);
    return 0;
}
"""
    kir_path = os.path.join(tmp, "tls_8kb.kir")
    c_host_path = os.path.join(tmp, "tls_host.c")
    c_exe_path = os.path.join(tmp, "tls_exe.c")
    with open(kir_path, "w", encoding="utf-8") as f:
        f.write(kir)
    with open(c_host_path, "w", encoding="utf-8") as f:
        f.write(c_host)
    with open(c_exe_path, "w", encoding="utf-8") as f:
        f.write(c_exe)

    cc = shutil.which("clang") or shutil.which("cc")
    host_bin = os.path.join(tmp, "tls_host")
    run_cmd([cc, "-O2", c_host_path, "-ldl", "-lpthread", "-o", host_bin])

    linkers = [("default", [])]
    if shutil.which("ld.lld"):
        linkers.append(("lld", ["-fuse-ld=lld"]))

    for opt_flag in ("-O0", "-O2"):
        tag = opt_flag[1:]
        obj_path = os.path.join(tmp, f"tls_8kb_{tag}.o")
        run_cmd([kova, "compile", kir_path, tgt, obj_path, opt_flag])

        readelf = shutil.which("readelf") or shutil.which("llvm-readelf")
        if readelf:
            rel_out = run_cmd([readelf, "-rW", obj_path]).stdout
            if is_a64:
                assert "R_AARCH64_TLSDESC_ADR_PAGE21" in rel_out, f"Missing TLSDESC_ADR_PAGE21:\n{rel_out}"
                assert "R_AARCH64_TLSDESC_LD64_LO12" in rel_out, f"Missing TLSDESC_LD64_LO12:\n{rel_out}"
                assert "R_AARCH64_TLSDESC_ADD_LO12" in rel_out, f"Missing TLSDESC_ADD_LO12:\n{rel_out}"
                assert "R_AARCH64_TLSDESC_CALL" in rel_out, f"Missing TLSDESC_CALL:\n{rel_out}"
                assert "R_AARCH64_TLSLE_" not in rel_out, f"Forbidden TLSLE in {obj_path}:\n{rel_out}"
                assert "R_AARCH64_TLSIE_" not in rel_out, f"Forbidden TLSIE in {obj_path}:\n{rel_out}"
            else:
                assert "R_X86_64_TLSGD" in rel_out, f"Missing R_X86_64_TLSGD in {obj_path}:\n{rel_out}"
                assert "__tls_get_addr" in rel_out, f"Missing __tls_get_addr PLT32 in {obj_path}:\n{rel_out}"
                assert "R_X86_64_GOTTPOFF" not in rel_out, f"Forbidden R_X86_64_GOTTPOFF in {obj_path}:\n{rel_out}"
                assert "R_X86_64_TPOFF32" not in rel_out, f"Forbidden R_X86_64_TPOFF32 in {obj_path}:\n{rel_out}"

        for ld_name, ld_flags in linkers:
            so_path = os.path.join(tmp, f"libkova_tls_8kb_{tag}_{ld_name}.so")
            exe_path = os.path.join(tmp, f"tls_le_exe_{tag}_{ld_name}")
            run_cmd([cc, "-shared", *ld_flags, obj_path, "-o", so_path])
            if readelf:
                dyn_out = run_cmd([readelf, "-d", so_path]).stdout
                assert "STATIC_TLS" not in dyn_out, f"Shared library {so_path} MUST NOT set STATIC_TLS:\n{dyn_out}"
                if is_a64:
                    rel_so = run_cmd([readelf, "-rW", so_path]).stdout
                    assert "R_AARCH64_TLSDESC" in rel_so, f"Missing dynamic R_AARCH64_TLSDESC in {so_path}:\n{rel_so}"

            out = run_cmd([host_bin, so_path]).stdout.strip()
            assert "TLS DLOPEN 8KB 2-THREAD PASS" in out, out

            # Verify linker GD/TLSDESC -> LE relaxation into a regular executable also works cleanly!
            run_cmd([cc, "-O2", *ld_flags, c_exe_path, obj_path, "-o", exe_path])
            exe_out = run_cmd([exe_path]).stdout.strip()
            assert "TLS-LE EXE RELAX PASS" in exe_out, exe_out

    print(f"  [{model}-dlopen] Linux {tgt} 8KB .tdata .so (0 STATIC_TLS) dlopen() + 2 pthreads + LE exe (-O0/-O2) PASS")


def test_k2_thinlto_exported_globals_native_aot(kova: str, tmp: str, tgt: str):
    """Live 2-module .kbc -> Thin-LTO (--thinlto-lib) -> native clang link & execute!
    Verifies exported .data, exported `used` .rodata, coalesced `weak` .rodata reuse,
    zero duplicate symbols, inlining of cross-module helper, and negative controls
    (local/TLS/plain-rodata helpers remain non-inlined)."""
    peer_kir = """module "tlto_peer"
data.mut @g_rw_counter = "\\x2a\\x00\\x00\\x00\\x00\\x00\\x00\\x00", align 8
used data @g_ro_scale = "\\x0a\\x00\\x00\\x00\\x00\\x00\\x00\\x00", align 8
weak data @g_wk_bias = "\\x07\\x00\\x00\\x00\\x00\\x00\\x00\\x00", align 8
local data.mut @g_priv_bias = "\\x03\\x00\\x00\\x00\\x00\\x00\\x00\\x00", align 8

fn @peer_bump_and_calc(i64) -> (i64) cc(c) {
entry(i64 %x):
    %prw = sym_addr.ptr<as0> @g_rw_counter
    %cur = load.i64 %prw, align 8
    %nxt = add.wrap.i64 %cur, %x
    store %prw, %nxt, align 8
    %pro = sym_addr.ptr<as0> @g_ro_scale
    %sc = load.i64 %pro, align 8
    %pwk = sym_addr.ptr<as0> @g_wk_bias
    %bs = load.i64 %pwk, align 8
    %m = mul.wrap.i64 %nxt, %sc
    %r = add.wrap.i64 %m, %bs
    ret %r
}

fn @peer_priv_helper(i64) -> (i64) cc(c) {
entry(i64 %x):
    %pl = sym_addr.ptr<as0> @g_priv_bias
    %v = load.i64 %pl, align 8
    %r = add.wrap.i64 %x, %v
    ret %r
}
"""
    caller_kir = """module "tlto_caller"
weak data @g_wk_bias = "\\x07\\x00\\x00\\x00\\x00\\x00\\x00\\x00", align 8
extern fn @peer_bump_and_calc(i64) -> (i64) cc(c)
extern fn @peer_priv_helper(i64) -> (i64) cc(c)

fn @caller_run(i64) -> (i64) cc(c) {
entry(i64 %x):
    %a = call.i64 @peer_bump_and_calc(%x)
    %b = call.i64 @peer_priv_helper(%a)
    ret %b
}
"""
    harness_c = """#include <stdint.h>
#include <stdio.h>
extern int64_t caller_run(int64_t x);
extern int64_t g_rw_counter;
int main(void) {
    // Call 1: g_rw_counter = 42 + 5 = 47; 47 * 10 + 7 = 477; + 3 = 480
    int64_t r1 = caller_run(5);
    // Call 2: g_rw_counter = 47 + 3 = 50; 50 * 10 + 7 = 507; + 3 = 510
    int64_t r2 = caller_run(3);
    if (r1 != 480 || r2 != 510 || g_rw_counter != 50) {
        fprintf(stderr, "FAIL: r1=%lld r2=%lld g_rw_counter=%lld\\n",
                (long long)r1, (long long)r2, (long long)g_rw_counter);
        return 1;
    }
    printf("K2-THINLTO-GLOBALS-AOT PASS r1=%lld r2=%lld g=%lld\\n",
           (long long)r1, (long long)r2, (long long)g_rw_counter);
    return 0;
}
"""
    peer_kir_p = os.path.join(tmp, "tlto_peer.kir")
    caller_kir_p = os.path.join(tmp, "tlto_caller.kir")
    peer_kbc_p = os.path.join(tmp, "tlto_peer.kbc")
    caller_kbc_p = os.path.join(tmp, "tlto_caller.kbc")
    peer_o_p = os.path.join(tmp, "tlto_peer.o")
    caller_o_p = os.path.join(tmp, "tlto_caller.o")
    harness_p = os.path.join(tmp, "tlto_harness.c")
    exe_p = os.path.join(tmp, "tlto_exe")

    for p, txt in [(peer_kir_p, peer_kir), (caller_kir_p, caller_kir), (harness_p, harness_c)]:
        with open(p, "w") as f:
            f.write(txt)

    run_cmd([kova, "encode", peer_kir_p, peer_kbc_p])
    run_cmd([kova, "encode", caller_kir_p, caller_kbc_p])
    sm_out = run_cmd([kova, "thinlto-summary", peer_kbc_p]).stdout.strip()
    assert "small_elig=1" in sm_out, f"expected exactly 1 small_elig in peer summary, got: {sm_out}"

    run_cmd([kova, "compile", peer_kbc_p, tgt, peer_o_p, "-O3"])
    run_cmd([kova, "compile", caller_kbc_p, tgt, caller_o_p, "-O3", "--thinlto-lib", peer_kbc_p])

    nm_out = run_cmd(["nm", caller_o_p]).stdout
    # `g_rw_counter` and `g_ro_scale` must be strictly UNDEFINED (`U`) in caller.o (0 duplicate defs!)
    for sym in ("g_rw_counter", "g_ro_scale"):
        lines = [ln for ln in nm_out.splitlines() if sym in ln]
        assert lines and all(" U " in ln for ln in lines), f"expected strictly U for {sym} in caller.o:\n{nm_out}"

    cc = shutil.which("clang") or shutil.which("cc")
    assert cc, "clang/cc required for native Thin-LTO link test"
    link_cmd = [cc, caller_o_p, peer_o_p, harness_p, "-o", exe_p]
    if platform.system() == "Darwin":
        link_cmd.append("-Wl,-dead_strip")
    run_cmd(link_cmd)
    exe_out = run_cmd([exe_p]).stdout.strip()
    assert "K2-THINLTO-GLOBALS-AOT PASS r1=480 r2=510 g=50" in exe_out, exe_out
    print(f"  [K2-ThinLTO-Globals] 2-module .kbc -> Thin-LTO -> native link & run PASS: {exe_out}")


def test_k9_libkova_rc3_error(libkova_path: str):
    lib = ctypes.CDLL(libkova_path)
    lib.kova_compile_kbc_mem.argtypes = [
        ctypes.c_char_p,
        ctypes.c_int64,
        ctypes.c_char_p,
        ctypes.c_int64,
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
    ]
    lib.kova_compile_kbc_mem.restype = ctypes.c_int64
    lib.kova_last_error.argtypes = []
    lib.kova_last_error.restype = ctypes.c_char_p

    bad_kir = (
        b'module "bad_k9_py"\n'
        b"fn @broken_py_k9(i64) -> (i64) cc(c) {\n"
        b"entry(i64 %x):\n"
        b"  %c = const.i32 1\n"
        b"  %r = add.wrap.i64 %x, %c\n"
        b"  ret %r\n"
        b"}\n"
    )
    out_ptr = ctypes.c_int64(123)
    out_len = ctypes.c_int64(456)
    rc = lib.kova_compile_kbc_mem(
        bad_kir, len(bad_kir), b"aarch64-macos", 2, ctypes.byref(out_ptr), ctypes.byref(out_len)
    )
    assert rc == -3, f"expected rc=-3, got {rc}"
    assert out_ptr.value == 0 and out_len.value == 0
    raw = lib.kova_last_error()
    assert raw is not None
    msg = raw.decode("ascii")
    assert "ir verify failed" in msg and "broken_py_k9" in msg, f"unexpected error: {msg!r}"
    print(f"  [K9] libkova kova_compile_kbc_mem rc=-3 clean ASCII error PASS: {msg}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--kova", default="", help="Path to kova CLI binary")
    ap.add_argument("--libkova", default="", help="Optional path to libkova.{dylib,so}")
    args = ap.parse_args()
    if not args.kova and not args.libkova:
        ap.error("at least one of --kova or --libkova must be provided")

    tgt = host_target()
    with tempfile.TemporaryDirectory(prefix="kova_w15a_") as tmp:
        if args.kova:
            test_k11_clang_preserve_interop(args.kova, tmp, tgt)
            test_k5_k3_k4_macos(args.kova, tmp, tgt)
            test_linux_dlopen_tls(args.kova, tmp, tgt)
            test_k2_thinlto_exported_globals_native_aot(args.kova, tmp, tgt)
        if args.libkova:
            test_k9_libkova_rc3_error(args.libkova)
    print("WAVE 15A NATIVE INTEROP SUITE PASS!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
