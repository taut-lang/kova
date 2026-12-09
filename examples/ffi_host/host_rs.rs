use std::ffi::CString;

#[link(name = "kova")]
unsafe extern "C" {
    fn kova_abi_version() -> i64;
    fn kova_verify_all_target_packs() -> i64;
    fn kova_verify_rules_count() -> i64;
    fn kova_verify_kir_cstr(src: *const u8) -> i64;
    fn kova_compile_kir_file(src: *const u8, target_id: i64, opt_level: i64, out_path: *const u8) -> i64;
    fn kova_jit_eval_2_i64(src: *const u8, fn_name: *const u8, a0: i64, a1: i64) -> i64;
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
        assert_eq!(ver, 700);
        let rules = kova_verify_all_target_packs();
        assert!(rules >= 100);
        let proved = kova_verify_rules_count();
        assert!(proved >= 14);
        assert_eq!(kova_verify_kir_cstr(kir.as_ptr() as *const u8), 1);
        let jit = kova_jit_eval_2_i64(kir.as_ptr() as *const u8, fn_name.as_ptr() as *const u8, 6, 9);
        assert_eq!(jit, 61);
        let wasm_sz = kova_compile_kir_file(kir.as_ptr() as *const u8, 4, 2, out_c.as_ptr() as *const u8);
        assert!(wasm_sz > 32);
        println!(
            "Rust host PASS: abi={}, pack_rules={}, proved={}, jit(6,9)={}, wasm={}B",
            ver, rules, proved, jit, wasm_sz
        );
    }
}
