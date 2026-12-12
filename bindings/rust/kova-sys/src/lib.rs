//! Raw C ABI declarations and minimal safe wrappers for `libkova`.

use std::ffi::{CStr, CString};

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
    pub fn kova_compile_kbc_mem(
        kbc_ptr: *const u8,
        kbc_len: i64,
        target_cstr: *const u8,
        opt_level: i64,
        out_ptr_slot: *mut i64,
        out_len_slot: *mut i64,
    ) -> i64;
    pub fn kova_free_buf(ptr: *const u8, len: i64);
    pub fn kova_supports_target(target_cstr: *const u8) -> i32;
    pub fn kova_last_error() -> *const u8;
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

pub fn supports_target(target: &str) -> bool {
    match CString::new(target) {
        Ok(c) => unsafe { kova_supports_target(c.as_ptr() as *const u8) != 0 },
        Err(_) => false,
    }
}

pub fn last_error() -> String {
    unsafe {
        let p = kova_last_error();
        if p.is_null() {
            String::new()
        } else {
            CStr::from_ptr(p as *const std::os::raw::c_char)
                .to_string_lossy()
                .into_owned()
        }
    }
}

pub fn compile_kbc_mem(kbc_or_kir: &[u8], target: &str, opt_level: i64) -> Result<Vec<u8>, String> {
    let c_target = CString::new(target).map_err(|e| e.to_string())?;
    let mut out_ptr: i64 = 0;
    let mut out_len: i64 = 0;
    let rc = unsafe {
        kova_compile_kbc_mem(
            kbc_or_kir.as_ptr(),
            kbc_or_kir.len() as i64,
            c_target.as_ptr() as *const u8,
            opt_level,
            &mut out_ptr,
            &mut out_len,
        )
    };
    if rc != 0 {
        return Err(format!("kova_compile_kbc_mem failed (rc={rc}): {}", last_error()));
    }
    if out_ptr == 0 || out_len < 0 {
        return Err("kova_compile_kbc_mem returned null output buffer".to_string());
    }
    let bytes = unsafe { std::slice::from_raw_parts(out_ptr as *const u8, out_len as usize).to_vec() };
    unsafe { kova_free_buf(out_ptr as *const u8, out_len) };
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rust_libkova_end_to_end() {
        assert!(abi_version() >= 710);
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

        // Wave 8A: zero-temp-file `kova_compile_kbc_mem` + `kova_free_buf` + parity with `kova_compile_file`
        let obj_mem = compile_kbc_mem(kir.as_bytes(), "aarch64-macos", 2)
            .expect("compile_kbc_mem aarch64-macos failed");
        assert!(obj_mem.len() > 256);
        assert_eq!(&obj_mem[0..4], &[0xcf, 0xfa, 0xed, 0xfe]);

        let pid = std::process::id();
        let tmp_kir = std::env::temp_dir().join(format!("kova_sys_parity_{pid}.kir"));
        let tmp_obj = std::env::temp_dir().join(format!("kova_sys_parity_{pid}.o"));
        std::fs::write(&tmp_kir, kir.as_bytes()).unwrap();
        let c_in = CString::new(tmp_kir.to_str().unwrap()).unwrap();
        let c_out = CString::new(tmp_obj.to_str().unwrap()).unwrap();
        let fsz = unsafe { kova_compile_file(c_in.as_ptr() as *const u8, 1, 2, c_out.as_ptr() as *const u8) };
        let obj_file = std::fs::read(&tmp_obj).unwrap();
        let _ = std::fs::remove_file(&tmp_kir);
        let _ = std::fs::remove_file(&tmp_obj);
        assert_eq!(fsz as usize, obj_mem.len());
        assert_eq!(obj_mem, obj_file);

        let obj_a64_linux = compile_kbc_mem(kir.as_bytes(), "aarch64-linux", 2)
            .expect("compile_kbc_mem aarch64-linux failed");
        assert_eq!(&obj_a64_linux[0..4], b"\x7fELF");
        assert_eq!(u16::from_le_bytes([obj_a64_linux[18], obj_a64_linux[19]]), 183);

        let err = compile_kbc_mem(kir.as_bytes(), "bogus-target", 2).unwrap_err();
        assert!(err.contains("unsupported target"), "unexpected error: {err}");

        // Wave 10: `kova_supports_target` returns 1/0 without mutating `kova_last_error()`
        let saved_err = last_error();
        assert!(saved_err.contains("unsupported target"));
        assert!(supports_target("aarch64-macos"));
        assert!(supports_target("x86_64-linux"));
        assert!(supports_target("x86_64-windows"));
        assert!(supports_target("aarch64-windows"));
        assert!(!supports_target("bogus-target"));
        assert_eq!(unsafe { kova_supports_target(std::ptr::null()) }, 0);
        assert_eq!(last_error(), saved_err);
    }
}
