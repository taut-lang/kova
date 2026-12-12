//! Raw C ABI declarations and minimal safe wrappers for `libkova`.

use std::ffi::CString;

pub const TARGET_AARCH64_MACOS: i64 = 1;
pub const TARGET_AARCH64_LINUX: i64 = 2;
pub const TARGET_X86_64_LINUX: i64 = 3;
pub const TARGET_X86_64_WIN64: i64 = 4;
pub const TARGET_RISCV32: i64 = 5;
pub const TARGET_RISCV64: i64 = 6;
pub const TARGET_XTENSA: i64 = 7;
pub const TARGET_WASM32: i64 = 8;

extern "C" {
    pub fn kova_abi_version() -> i64;
    pub fn kova_verify_all_target_packs() -> i64;
    pub fn kova_verify_rules_count() -> i64;
    pub fn kova_verify_kir_cstr(src: *const u8) -> i64;
    pub fn kova_compile_kir_file(
        src: *const u8,
        target_id: i64,
        opt_level: i64,
        out_path: *const u8,
    ) -> i64;
    pub fn kova_compile_file(
        in_path: *const u8,
        target_id: i64,
        opt_level: i64,
        out_path: *const u8,
    ) -> i64;
    pub fn kova_build_exe_file(
        src: *const u8,
        target_id: i64,
        opt_level: i64,
        entry_cstr: *const u8,
        out_path: *const u8,
    ) -> i64;
    pub fn kova_jit_eval_2_i64(
        src: *const u8,
        fn_name: *const u8,
        a0: i64,
        a1: i64,
    ) -> i64;
    pub fn kova_compile_smoke_code_bytes(target_id: i64, opt_level: i64) -> i64;
}

pub fn abi_version() -> i64 {
    unsafe { kova_abi_version() }
}

pub fn verify_all_target_packs() -> i64 {
    unsafe { kova_verify_all_target_packs() }
}

pub fn jit_eval_2_i64(kir_src: &str, fn_name: &str, a0: i64, a1: i64) -> Result<i64, String> {
    let c_src = CString::new(kir_src).map_err(|e| e.to_string())?;
    let c_fn = CString::new(fn_name).map_err(|e| e.to_string())?;
    Ok(unsafe { kova_jit_eval_2_i64(c_src.as_ptr() as *const u8, c_fn.as_ptr() as *const u8, a0, a1) })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rust_libkova_end_to_end() {
        assert!(abi_version() >= 700);
        assert!(verify_all_target_packs() >= 5);
        let kir = "module \"rs_demo\"\n\
                   fn @add_mul(i64, i64) -> (i64) cc(c) {\n\
                   entry(i64 %x, i64 %y):\n\
                       %m = mul.i64 %x, %y\n\
                       %r = add.i64 %m, %y\n\
                       ret %r\n\
                   }\n";
        let v = jit_eval_2_i64(kir, "add_mul", 6, 9).expect("MAP_JIT eval failed");
        assert_eq!(v, 63);
    }
}
