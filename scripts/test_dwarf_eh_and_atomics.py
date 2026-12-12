#!/usr/bin/env python3
"""scripts/test_dwarf_eh_and_atomics.py — Live Hardware Cross-Frame DWARF EH Unwind,
Narrow-Width Atomics (i8/i16/i32), and Multi-Thread Native TLS Verification Suite.

Runs LIVE on host (macOS ARM64, Linux x86_64, Linux ARM64) at BOTH -O0 and -O2:
  1. Clang++ `throw` -> Kova `OP_INVOKE` + `OP_LANDINGPAD` (`personality @__gxx_personality_v0`)
     with callee-saved register preservation across unwind + `__cxa_begin_catch`/`__cxa_end_catch`!
  2. Reverse direction: Clang++ `try { kova_middle(...); } catch (int64_t)` unwinding cleanly
     through a plain `"zR"` Kova frame and restoring every caller callee-saved register!
  3. Native packed-struct narrow atomics (`i8`/`i16`/`i32` load/store/add/xchg/and/or/cas)
     verifying wrap-around, exact old-value return, and zero corruption of adjacent bytes!
  4. Native 4-thread `pthread` TLS test verifying independent per-thread `tls @sym` slots!
"""

import argparse
import os
import platform
import shutil
import subprocess
import sys
import tempfile


KOVA_EH_KIR = r"""module "live_eh_atomics_tls"

extern fn @__gxx_personality_v0() -> (i32) cc(c)
extern fn @__cxa_begin_catch(ptr<as0>) -> (ptr<as0>) cc(c)
extern fn @__cxa_end_catch() -> () cc(c)
extern fn @clang_throw_or_ret(i64, i64) -> (i64) cc(c)
extern fn @clang_always_throw(i64) -> (i64) cc(c)
extern fn @clang_throw_typed(i64) -> (i64) cc(c)

tls @kova_thr_slot = "\x2a\x00\x00\x00\x00\x00\x00\x00", align 8

; 1. Kova function catching a C++ exception thrown inside Clang++!
fn @kova_catch_cpp(i64, i64) -> (i64) cc(c) personality @__gxx_personality_v0 {
entry(i64 %do_throw, i64 %val):
    %c1000 = const.i64 1000
    %saved = add.wrap.i64 %val, %c1000
    %r = invoke.i64 @clang_throw_or_ret(%do_throw, %val) to norm() unwind lpad()
norm():
    %out_n = add.wrap.i64 %r, %saved
    ret %out_n
lpad():
    %exc = landingpad.ptr<as0>
    %sel = landingpad_sel.i64
    %cptr = call.ptr<as0> @__cxa_begin_catch(%exc)
    %cval = load.i64 %cptr, align 8
    call.void @__cxa_end_catch()
    %z = const.i64 0
    %has_sel = icmp.ne %sel, %z
    %bonus = select.i64 %has_sel, %c1000, %z
    %s1 = add.wrap.i64 %cval, %saved
    %out_c = add.wrap.i64 %s1, %bonus
    ret %out_c
}

; 1b. Multi-clause C++ RTTI landingpad (`catch @_ZTIi, catch @_ZTId, catch null`)!
fn @kova_catch_typed(i64) -> (i64) cc(c) personality @__gxx_personality_v0 {
entry(i64 %kind):
    %r = invoke.i64 @clang_throw_typed(%kind) to norm() unwind lpad()
norm():
    ret %r
lpad():
    %exc = landingpad.ptr<as0> catch @_ZTIi, catch @_ZTId, catch null
    %sel = landingpad_sel.i64
    %c1 = const.i64 1
    %is_int = icmp.eq %sel, %c1
    br %is_int, got_int(), check_dbl()
got_int():
    %pi = call.ptr<as0> @__cxa_begin_catch(%exc)
    %vi = load.i32 %pi, align 4
    call.void @__cxa_end_catch()
    %wi = sext.i64 %vi
    %k1000 = const.i64 1000
    %ri = add.wrap.i64 %wi, %k1000
    ret %ri
check_dbl():
    %c2 = const.i64 2
    %is_dbl = icmp.eq %sel, %c2
    br %is_dbl, got_dbl(), got_other()
got_dbl():
    %pd = call.ptr<as0> @__cxa_begin_catch(%exc)
    %vd = load.f64 %pd, align 8
    call.void @__cxa_end_catch()
    %c10f = const.f64 10.0
    %scaled = fmul.f64 %vd, %c10f
    %wd = fptosi.i64 %scaled
    %k2000 = const.i64 2000
    %rd = add.wrap.i64 %wd, %k2000
    ret %rd
got_other():
    %po = call.ptr<as0> @__cxa_begin_catch(%exc)
    %vo = load.i64 %po, align 8
    call.void @__cxa_end_catch()
    %k3000 = const.i64 3000
    %ro = add.wrap.i64 %vo, %k3000
    ret %ro
}

; 1c. Mixed cleanup + typed catch + `resume %exc` rethrow to outer Clang++ catcher!
fn @kova_cleanup_and_resume(ptr<as0>, i64) -> (i64) cc(c) personality @__gxx_personality_v0 {
entry(ptr<as0> %flag, i64 %kind):
    %r = invoke.i64 @clang_throw_typed(%kind) to norm() unwind lpad()
norm():
    ret %r
lpad():
    %exc = landingpad.cleanup.ptr<as0> catch @_ZTIi
    %sel = landingpad_sel.i64
    %c777 = const.i64 777
    store %flag, %c777, align 8
    %z = const.i64 0
    %is_clean = icmp.eq %sel, %z
    br %is_clean, do_resume(), do_int()
do_resume():
    resume %exc
do_int():
    %pi = call.ptr<as0> @__cxa_begin_catch(%exc)
    %vi = load.i32 %pi, align 4
    call.void @__cxa_end_catch()
    %wi = sext.i64 %vi
    ret %wi
}

; 1d. Typed-only catch (`catch @_ZTIi`, NO cleanup, NO catch-all): non-int throws MUST bypass this frame!
fn @kova_typed_bypass(i64) -> (i64) cc(c) personality @__gxx_personality_v0 {
entry(i64 %kind):
    %r = invoke.i64 @clang_throw_typed(%kind) to norm() unwind lpad()
norm():
    ret %r
lpad():
    %exc = landingpad.ptr<as0> catch @_ZTIi
    %pi = call.ptr<as0> @__cxa_begin_catch(%exc)
    %vi = load.i32 %pi, align 4
    call.void @__cxa_end_catch()
    %wi = sext.i64 %vi
    ret %wi
}

; 2. Plain Kova frame (no personality, `"zR"` CIE) that uses multiple callee-saved regs
;    and calls a throwing Clang++ function — Clang++ caller catches and checks its regs!
fn @kova_middle_unwind(i64, i64, i64, i64) -> (i64) cc(c) {
entry(i64 %a, i64 %b, i64 %c, i64 %d):
    %t1 = add.wrap.i64 %a, %b
    %t2 = mul.wrap.i64 %c, %d
    %t3 = xor.i64 %t1, %t2
    %t4 = add.wrap.i64 %t3, %a
    %res = call.i64 @clang_always_throw(%t4)
    %out = add.wrap.i64 %res, %t1
    %out2 = add.wrap.i64 %out, %t2
    %out3 = add.wrap.i64 %out2, %t3
    ret %out3
}

; 3. Narrow-width atomic operations (`i8`/`i16`/`i32`) on a C-provided packed struct!
fn @kova_narrow_atomics_packed(ptr<as0>) -> (i64) cc(c) {
entry(ptr<as0> %buf):
    %c1 = const.i64 1
    %c4 = const.i64 4
    %c8 = const.i64 8
    %p1 = ptr_add.ptr<as0> %buf, %c1
    %d5 = const.i8 5
    %old_add = atomic_add.seq_cst.i8 %p1, %d5
    %m10 = const.i8 16
    %old_or = atomic_or.acq_rel.i8 %p1, %m10
    %m0f = const.i8 15
    %old_and = atomic_and.acq_rel.i8 %p1, %m0f
    %v33 = const.i8 51
    %old_xchg = atomic_xchg.seq_cst.i8 %p1, %v33
    %v44 = const.i8 68
    %old_cas = atomic_cas.seq_cst.i8 %p1, %v33, %v44
    %cur8 = atomic_load.seq_cst.i8 %p1

    %p4 = ptr_add.ptr<as0> %buf, %c4
    %hd10 = const.i16 10
    %h_old_add = atomic_add.seq_cst.i16 %p4, %hd10
    %hm = const.i16 256
    %h_old_or = atomic_or.acq_rel.i16 %p4, %hm
    %h_and_m = const.i16 255
    %h_old_and = atomic_and.acq_rel.i16 %p4, %h_and_m
    %h_new = const.i16 4369
    %h_old_cas = atomic_cas.seq_cst.i16 %p4, %h_old_and, %h_new

    %p8 = ptr_add.ptr<as0> %buf, %c8
    %wd = const.i32 234
    %w_old = atomic_add.seq_cst.i32 %p8, %wd
    %w_x = const.i32 7777
    %w_old_x = atomic_xchg.seq_cst.i32 %p8, %w_x

    %a0 = zext.i64 %old_add
    %a1 = zext.i64 %old_or
    %a2 = zext.i64 %old_and
    %a3 = zext.i64 %old_xchg
    %a4 = zext.i64 %old_cas
    %a5 = zext.i64 %cur8
    %b0 = zext.i64 %h_old_add
    %b1 = zext.i64 %h_old_or
    %b2 = zext.i64 %h_old_and
    %b3 = zext.i64 %h_old_cas
    %w0 = zext.i64 %w_old
    %w1 = zext.i64 %w_old_x
    %s1 = add.wrap.i64 %a0, %a1
    %s2 = add.wrap.i64 %s1, %a2
    %s3 = add.wrap.i64 %s2, %a3
    %s4 = add.wrap.i64 %s3, %a4
    %s5 = add.wrap.i64 %s4, %a5
    %s6 = add.wrap.i64 %s5, %b0
    %s7 = add.wrap.i64 %s6, %b1
    %s8 = add.wrap.i64 %s7, %b2
    %s9 = add.wrap.i64 %s8, %b3
    %s10 = add.wrap.i64 %s9, %w0
    %tot = add.wrap.i64 %s10, %w1
    ret %tot
}

; 3b. High-register-pressure `atomic_cas` + `atomic_add` (stresses AArch64 x11/x12/x13 alias-proof LL/SC staging!)
fn @kova_cas_high_pressure(ptr<as0>, i64, i64, i64) -> (i64) cc(c) {
entry(ptr<as0> %p, i64 %a, i64 %b, i64 %c):
    %k1 = add.wrap.i64 %a, %b
    %k2 = xor.i64 %b, %c
    %exp = add.wrap.i64 %a, %c
    %des = add.wrap.i64 %k1, %k2
    %old1 = atomic_cas.seq_cst.i64 %p, %exp, %des
    %old2 = atomic_add.seq_cst.i64 %p, %k2
    %cur = atomic_load.seq_cst.i64 %p
    %s1 = add.wrap.i64 %old1, %old2
    %s2 = add.wrap.i64 %s1, %cur
    %s3 = add.wrap.i64 %s2, %k1
    ret %s3
}

; 4. Native thread-local storage (`tls @kova_thr_slot`)
fn @kova_tls_get() -> (i64) cc(c) {
entry():
    %p = sym_addr.ptr<as0> @kova_thr_slot
    %v = load.i64 %p, align 8
    ret %v
}

fn @kova_tls_add(i64) -> (i64) cc(c) {
entry(i64 %d):
    %p = sym_addr.ptr<as0> @kova_thr_slot
    %v = load.i64 %p, align 8
    %nv = add.wrap.i64 %v, %d
    store %p, %nv, align 8
    ret %nv
}
"""

CPP_DRIVER = r"""
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <pthread.h>
#include <unistd.h>

extern "C" {
int64_t kova_catch_cpp(int64_t do_throw, int64_t val);
int64_t kova_catch_typed(int64_t kind);
int64_t kova_cleanup_and_resume(int64_t* flag, int64_t kind);
int64_t kova_typed_bypass(int64_t kind);
int64_t kova_middle_unwind(int64_t a, int64_t b, int64_t c, int64_t d);
int64_t kova_narrow_atomics_packed(void* buf);
int64_t kova_cas_high_pressure(int64_t* slot, int64_t a, int64_t b, int64_t c);
int64_t kova_tls_get(void);
int64_t kova_tls_add(int64_t d);

int64_t clang_throw_or_ret(int64_t should_throw, int64_t val) {
    if (should_throw) {
        throw val;
    }
    return val * 3;
}

int64_t clang_always_throw(int64_t v) {
    throw (v + 7);
}

int64_t clang_throw_typed(int64_t kind) {
    if (kind == 1) throw (int)42;
    if (kind == 2) throw (double)3.5;
    if (kind == 3) throw (int64_t)99;
    return 1234;
}
}

struct __attribute__((packed)) PackedAtomicBuf {
    uint8_t  b0, b1, b2, b3;
    uint16_t h0, h1;
    uint32_t w0, w1;
};

__attribute__((noinline))
static int64_t test_reverse_unwind_callee_saved(int64_t k1, int64_t k2, int64_t k3, int64_t k4) {
    int64_t caught = -1;
    try {
        kova_middle_unwind(k1, k2, k3, k4);
        assert(false && "must have unwound!");
    } catch (int64_t e) {
        caught = e;
    }
    // Verify caller's callee-saved registers k1..k4 survived unwind intact!
    return caught + k1 * 10 + k2 * 100 + k3 * 1000 + k4 * 10000;
}

struct ThrArg {
    int tid;
    int64_t observed;
};

static void* tls_worker(void* raw) {
    ThrArg* arg = (ThrArg*)raw;
    int64_t init = kova_tls_get();
    assert(init == 42);
    int64_t delta = (int64_t)(arg->tid + 1) * 100;
    int64_t after1 = kova_tls_add(delta);
    assert(after1 == 42 + delta);
    usleep(5000);
    int64_t after2 = kova_tls_add(7);
    assert(after2 == 42 + delta + 7);
    arg->observed = kova_tls_get();
    return nullptr;
}

int main() {
    // 1. Clang++ throw -> Kova OP_INVOKE + OP_LANDINGPAD
    int64_t norm = kova_catch_cpp(0, 17);
    assert(norm == 17 * 3 + 1017);
    int64_t caught = kova_catch_cpp(1, 42);
    // expected: cval(42) + saved(1042) + bonus(1000) = 2084
    assert(caught == 2084);
    int64_t caught2 = kova_catch_cpp(1, -123);
    assert(caught2 == (-123) + (1000 - 123) + 1000);

    // 1b. Multi-clause C++ RTTI catch (`_ZTIi` / `_ZTId` / `catch null`)
    assert(kova_catch_typed(0) == 1234);
    assert(kova_catch_typed(1) == 1042); // int(42) -> sel=1 -> 1042
    assert(kova_catch_typed(2) == 2035); // double(3.5) -> sel=2 -> 2035
    assert(kova_catch_typed(3) == 3099); // int64_t(99) -> sel=3 (catch null) -> 3099

    // 1c. Cleanup + typed catch + `resume %exc` rethrow to outer Clang++ `catch (double)`
    int64_t cleanup_flag = 0;
    assert(kova_cleanup_and_resume(&cleanup_flag, 1) == 42);
    assert(cleanup_flag == 777);
    cleanup_flag = 0;
    double resumed_d = 0.0;
    try {
        kova_cleanup_and_resume(&cleanup_flag, 2);
        assert(false && "expected resume to rethrow double!");
    } catch (double d) {
        resumed_d = d;
    }
    assert(cleanup_flag == 777);
    assert(resumed_d == 3.5);

    // 1d. Typed-only catch (`catch @_ZTIi` without cleanup/catch-all) skips Kova landingpad for `double`!
    assert(kova_typed_bypass(1) == 42);
    double bypassed_d = 0.0;
    try {
        kova_typed_bypass(2);
        assert(false && "expected double to bypass int-only landingpad!");
    } catch (double d) {
        bypassed_d = d;
    }
    assert(bypassed_d == 3.5);

    // 2. Reverse direction: Clang++ try { kova_middle_unwind(...) } catch (int64_t)
    int64_t t1 = 11 + 22;
    int64_t t2 = 3 * 5;
    int64_t t3 = t1 ^ t2;
    int64_t t4 = t3 + 11;
    int64_t exp_rev = (t4 + 7) + 11 * 10 + 22 * 100 + 3 * 1000 + 5 * 10000;
    int64_t got_rev = test_reverse_unwind_callee_saved(11, 22, 3, 5);
    assert(got_rev == exp_rev);

    // 3. Narrow-width atomics on packed struct + neighbor byte isolation
    PackedAtomicBuf buf;
    buf.b0 = 0xAA; buf.b1 = 0xFD; buf.b2 = 0xBB; buf.b3 = 0xCC;
    buf.h0 = 0xFFFA; buf.h1 = 0x1234;
    buf.w0 = 1000; buf.w1 = 0xDEADBEEFU;
    int64_t sum = kova_narrow_atomics_packed(&buf);
    // i8: old_add=253, old_or=2, old_and=18, old_xchg=2, old_cas=51, cur8=68
    // i16: 65530+10->4, 4|256->260, 260&255->4, cas(expect 260? wait: old_and=260, cur=4 -> cas fails! returns 4, buf.h0 stays 4)
    // i32: old_add=1000, cur=1234, xchg->7777 returns 1234
    int64_t exp_sum = 253 + 2 + 18 + 2 + 51 + 68 + 65530 + 4 + 260 + 4 + 1000 + 1234;
    assert(sum == exp_sum);
    assert(buf.b0 == 0xAA && buf.b1 == 0x44 && buf.b2 == 0xBB && buf.b3 == 0xCC);
    assert(buf.h0 == 4 && buf.h1 == 0x1234);
    assert(buf.w0 == 7777 && buf.w1 == 0xDEADBEEFU);

    // 3b. High-register-pressure 64-bit atomic_cas + atomic_add (x11/x12/x13 alias-proof LL/SC!)
    int64_t cas_slot = 10 + 30; // exp = a + c = 40
    int64_t hp = kova_cas_high_pressure(&cas_slot, 10, 20, 30);
    // k1=30, k2=20^30=10, exp=40, des=40 -> wait use distinct des: a=10, b=25, c=30
    // Re-test with distinct exp != des:
    int64_t cas_slot2 = 10 + 30; // exp = 40
    int64_t hp2 = kova_cas_high_pressure(&cas_slot2, 10, 25, 30);
    // k1 = 35, k2 = 25^30 = 7, exp = 40, des = 42 -> cas succeeds: old1=40, slot=42; add(7): old2=42, slot=49; sum = 40+42+49+35 = 166
    (void)hp;
    assert(cas_slot2 == 49);
    assert(hp2 == 166);

    // 4. Multi-threaded native TLS isolation across 4 pthreads + main thread!
    assert(kova_tls_get() == 42);
    assert(kova_tls_add(1) == 43);
    pthread_t th[4];
    ThrArg args[4];
    for (int i = 0; i < 4; i++) {
        args[i].tid = i;
        args[i].observed = 0;
        assert(pthread_create(&th[i], nullptr, tls_worker, &args[i]) == 0);
    }
    for (int i = 0; i < 4; i++) {
        assert(pthread_join(th[i], nullptr) == 0);
        assert(args[i].observed == 42 + (int64_t)(i + 1) * 100 + 7);
    }
    assert(kova_tls_get() == 43);

    std::printf("LIVE DWARF EH + NARROW ATOMICS + 4-THREAD TLS PASS! (caught=%lld, rev=%lld, atomics=%lld, tls=%lld)\n",
                (long long)caught, (long long)got_rev, (long long)sum, (long long)kova_tls_get());
    return 0;
}
"""


def detect_host_target() -> str:
    sys_name = platform.system().lower()
    mach = platform.machine().lower()
    if sys_name == "darwin":
        return "aarch64-macos" if ("arm" in mach or "aarch64" in mach) else "x86_64-macos"
    if sys_name == "linux":
        return "aarch64-linux" if ("arm" in mach or "aarch64" in mach) else "x86_64-linux"
    raise RuntimeError(f"Unsupported host for live DWARF EH test: {sys_name}/{mach}")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--kova", default="kova", help="Path to kova compiler binary")
    args = ap.parse_args()

    kova = args.kova
    if not os.path.isabs(kova) and not os.path.exists(kova):
        found = shutil.which(kova)
        if found:
            kova = found
    cxx = shutil.which("clang++") or shutil.which("g++")
    if not cxx:
        print("ERR: clang++ or g++ required for live C++ cross-frame unwind test", file=sys.stderr)
        return 1

    host_target = detect_host_target()
    with tempfile.TemporaryDirectory(prefix="kova_w5_eh_") as tmp:
        kir_path = os.path.join(tmp, "live_eh.kir")
        cpp_path = os.path.join(tmp, "driver.cpp")
        with open(kir_path, "w", encoding="utf-8") as f:
            f.write(KOVA_EH_KIR)
        with open(cpp_path, "w", encoding="utf-8") as f:
            f.write(CPP_DRIVER)

        for opt_flag in ["-O0", "-O2"]:
            obj_path = os.path.join(tmp, f"live_eh_{opt_flag[1:]}.o")
            bin_path = os.path.join(tmp, f"driver_{opt_flag[1:]}")
            c_cmd = [kova, "compile", kir_path, host_target, obj_path, opt_flag]
            cp = subprocess.run(c_cmd, capture_output=True, text=True)
            if cp.returncode != 0:
                print(f"FAIL kova compile ({host_target} {opt_flag}):\n{cp.stdout}\n{cp.stderr}", file=sys.stderr)
                return 2

            link_cmd = [cxx, "-O2", cpp_path, obj_path, "-lpthread", "-o", bin_path]
            lp = subprocess.run(link_cmd, capture_output=True, text=True)
            if lp.returncode != 0:
                print(f"FAIL C++ link ({host_target} {opt_flag}):\n{lp.stdout}\n{lp.stderr}", file=sys.stderr)
                return 3

            rp = subprocess.run([bin_path], capture_output=True, text=True, timeout=30)
            if rp.returncode != 0:
                print(f"FAIL live execution ({host_target} {opt_flag}, rc={rp.returncode}):\n{rp.stdout}\n{rp.stderr}", file=sys.stderr)
                return 4
            print(f"  [{host_target} {opt_flag}] {rp.stdout.strip()}")

        # Also cross-compile to x86_64-macos, x86_64-linux, aarch64-linux & verify EH/TLS object headers!
        for xtgt in ["x86_64-macos", "x86_64-linux", "aarch64-linux"]:
            xobj = os.path.join(tmp, f"cross_{xtgt}.o")
            xp = subprocess.run([kova, "compile", kir_path, xtgt, xobj, "-O2"], capture_output=True, text=True)
            if xp.returncode != 0:
                print(f"FAIL cross-compile {xtgt}:\n{xp.stdout}\n{xp.stderr}", file=sys.stderr)
                return 5
            data = open(xobj, "rb").read()
            if "macos" in xtgt:
                assert data[:4] == b"\xcf\xfa\xed\xfe", f"{xtgt}: bad Mach-O magic"
                assert b"__gcc_except_tab" in data and b"__eh_frame" in data and b"__thread_vars" in data
            else:
                assert data[:4] == b"\x7fELF", f"{xtgt}: bad ELF magic"
                assert b".gcc_except_table" in data and b".rela.eh_frame" in data and b".tdata" in data
            print(f"  [cross {xtgt}] PASS ({len(data)}B, EH + LSDA + TLS verified)")

    print("ALL LIVE DWARF EH + NARROW ATOMICS + MULTI-THREAD TLS TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
