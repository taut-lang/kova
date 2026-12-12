use std::ffi::CString;

#[link(name = "kova")]
unsafe extern "C" {
    fn kova_abi_version() -> i64;
    fn kova_verify_all_target_packs() -> i64;
    fn kova_verify_rules_count() -> i64;
    fn kova_verify_kir_cstr(src: *const u8) -> i64;
    fn kova_compile_kir_file(src: *const u8, target_id: i64, opt_level: i64, out_path: *const u8) -> i64;
    fn kova_jit_eval_2_i64(src: *const u8, fn_name: *const u8, a0: i64, a1: i64) -> i64;
    fn kova_compile_kbc_mem(
        kbc_ptr: *const u8,
        kbc_len: i64,
        target_cstr: *const u8,
        opt_level: i64,
        out_ptr_slot: *mut i64,
        out_len_slot: *mut i64,
    ) -> i64;
    fn kova_free_buf(ptr: *const u8, len: i64);
    fn kova_last_error() -> *const u8;
}

fn main() {
    let kir = CString::new(
        "module \"rs_host_demo\"\n\
         fn @compute(i64, i64) -> (i64) cc(c) {\n\
         bb0(i64 %x, i64 %y):\n\
           %p = mul.wrap.i64 %x, %y\n\
           %k = const.i64 7\n\
           %r = add.wrap.i64 %p, %k\n\
           ret %r\n\
         }\n",
    )
    .unwrap();
    let fn_name = CString::new("compute").unwrap();
    let out_wasm = std::env::args().nth(1).unwrap_or_else(|| "/tmp/libkova_rs_test.wasm".into());
    let out_c = CString::new(out_wasm).unwrap();

    unsafe {
        let ver = kova_abi_version();
        assert_eq!(ver, 710);
        let rules = kova_verify_all_target_packs();
        assert!(rules >= 100);
        let proved = kova_verify_rules_count();
        assert!(proved >= 14);
        assert_eq!(kova_verify_kir_cstr(kir.as_ptr() as *const u8), 1);
        let jit = kova_jit_eval_2_i64(kir.as_ptr() as *const u8, fn_name.as_ptr() as *const u8, 6, 9);
        assert_eq!(jit, 61);
        let wasm_sz = kova_compile_kir_file(kir.as_ptr() as *const u8, 4, 2, out_c.as_ptr() as *const u8);
        assert!(wasm_sz > 32);

        // Wave 8A: zero-temp-file `kova_compile_kbc_mem` + `kova_free_buf` + `kova_last_error`
        let target_c = CString::new("x86_64-linux").unwrap();
        let mut out_ptr: i64 = 0;
        let mut out_len: i64 = 0;
        let rc = kova_compile_kbc_mem(
            kir.as_bytes().as_ptr(),
            kir.as_bytes().len() as i64,
            target_c.as_ptr() as *const u8,
            2,
            &mut out_ptr,
            &mut out_len,
        );
        assert_eq!(rc, 0);
        assert!(out_ptr != 0 && out_len > 256);
        let slice = std::slice::from_raw_parts(out_ptr as *const u8, out_len as usize);
        assert_eq!(&slice[0..4], b"\x7fELF");
        kova_free_buf(out_ptr as *const u8, out_len);
        let err_p = kova_last_error();
        assert!(!err_p.is_null());

        println!(
            "Rust host PASS: abi={}, pack_rules={}, proved={}, jit(6,9)={}, wasm={}B, mem_x64_elf={}B",
            ver, rules, proved, jit, wasm_sz, out_len
        );
    }
}
