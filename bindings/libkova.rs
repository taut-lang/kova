// Auto-generated Safe Rust Zero-Copy FFI Bindings by Taut (`--export rust`)
#![allow(dead_code, non_snake_case)]

mod sys {
use std::ffi::{c_char, c_void};

#[link(name = "libkova")]
unsafe extern "C" {
pub fn taut_rc_dec(p: i64);
pub fn taut_rc_get_len(p: i64) -> i64;
pub fn taut_list_filled(len: i64, init_val: i64, elem_is_rc: i64) -> i64;
pub fn taut_obj_fields_ptr(p: i64) -> *mut c_void;
pub fn taut_text_new(data_ptr: i64, byte_len: i64) -> i64;
pub fn taut_text_data_ptr(p: i64) -> *const c_char;
pub fn taut_text_byte_len(p: i64) -> i64;
pub fn taut_rt_live_objects() -> i64;
        pub fn kova_abi_version() -> i64;
        pub fn kova_verify_all_target_packs() -> i64;
        pub fn kova_verify_rules_count() -> i64;
        pub fn kova_verify_kir_cstr(src: i64) -> i64;
        pub fn kova_compile_kir_file(src: i64, target_id: i64, opt_level: i64, out_path: i64) -> i64;
        pub fn kova_build_exe_file(src: i64, target_id: i64, opt_level: i64, entry_cstr: i64, out_path: i64) -> i64;
        pub fn kova_jit_eval_2_i64(src: i64, fn_name: i64, a0: i64, a1: i64) -> i64;
        pub fn kova_compile_smoke_code_bytes(target_id: i64, opt_level: i64) -> i64;
    }
}

struct ScopedTautText(i64);
impl ScopedTautText {
fn new(s: &str) -> Self { Self(unsafe { sys::taut_text_new(s.as_ptr() as i64, s.len() as i64) }) }
}
impl Drop for ScopedTautText { fn drop(&mut self) { unsafe { sys::taut_rc_dec(self.0); } } }

pub struct TautTensorF64(i64);
impl TautTensorF64 {
pub fn from_slice(xs: &[f64]) -> Self {
unsafe {
let h = sys::taut_list_filled(xs.len() as i64, 0, 0);
if !xs.is_empty() {
std::ptr::copy_nonoverlapping(xs.as_ptr(), sys::taut_obj_fields_ptr(h) as *mut f64, xs.len());
}
Self(h)
}
}
pub fn as_slice(&self) -> &[f64] {
unsafe {
let len = sys::taut_rc_get_len(self.0).max(0) as usize;
if len == 0 { &[] } else { std::slice::from_raw_parts(sys::taut_obj_fields_ptr(self.0) as *const f64, len) }
}
}
}
impl std::ops::Deref for TautTensorF64 { type Target = [f64]; fn deref(&self) -> &[f64] { self.as_slice() } }
impl Drop for TautTensorF64 { fn drop(&mut self) { unsafe { sys::taut_rc_dec(self.0); } } }

pub struct TautTensorI64(i64);
impl TautTensorI64 {
pub fn from_slice(xs: &[i64]) -> Self {
unsafe {
let h = sys::taut_list_filled(xs.len() as i64, 0, 0);
if !xs.is_empty() {
std::ptr::copy_nonoverlapping(xs.as_ptr(), sys::taut_obj_fields_ptr(h) as *mut i64, xs.len());
}
Self(h)
}
}
pub fn as_slice(&self) -> &[i64] {
unsafe {
let len = sys::taut_rc_get_len(self.0).max(0) as usize;
if len == 0 { &[] } else { std::slice::from_raw_parts(sys::taut_obj_fields_ptr(self.0) as *const i64, len) }
}
}
}
impl std::ops::Deref for TautTensorI64 { type Target = [i64]; fn deref(&self) -> &[i64] { self.as_slice() } }
impl Drop for TautTensorI64 { fn drop(&mut self) { unsafe { sys::taut_rc_dec(self.0); } } }

fn take_taut_text(h: i64) -> String {
unsafe {
let ptr = sys::taut_text_data_ptr(h) as *const u8;
let len = sys::taut_text_byte_len(h).max(0) as usize;
let s = String::from_utf8_lossy(std::slice::from_raw_parts(ptr, len)).into_owned();
sys::taut_rc_dec(h);
s
}
}

pub fn live_objects() -> i64 { unsafe { sys::taut_rt_live_objects() } }

pub fn kova_abi_version() -> i64 {
    unsafe { sys::kova_abi_version() }
}

pub fn kova_verify_all_target_packs() -> i64 {
    unsafe { sys::kova_verify_all_target_packs() }
}

pub fn kova_verify_rules_count() -> i64 {
    unsafe { sys::kova_verify_rules_count() }
}

pub fn kova_verify_kir_cstr(src: i64) -> i64 {
    unsafe { sys::kova_verify_kir_cstr(src) }
}

pub fn kova_compile_kir_file(src: i64, target_id: i64, opt_level: i64, out_path: i64) -> i64 {
    unsafe { sys::kova_compile_kir_file(src, target_id, opt_level, out_path) }
}

pub fn kova_build_exe_file(src: i64, target_id: i64, opt_level: i64, entry_cstr: i64, out_path: i64) -> i64 {
    unsafe { sys::kova_build_exe_file(src, target_id, opt_level, entry_cstr, out_path) }
}

pub fn kova_jit_eval_2_i64(src: i64, fn_name: i64, a0: i64, a1: i64) -> i64 {
    unsafe { sys::kova_jit_eval_2_i64(src, fn_name, a0, a1) }
}

pub fn kova_compile_smoke_code_bytes(target_id: i64, opt_level: i64) -> i64 {
    unsafe { sys::kova_compile_smoke_code_bytes(target_id, opt_level) }
}

