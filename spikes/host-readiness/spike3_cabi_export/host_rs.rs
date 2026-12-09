// Independent Rust host linking `libkova_probe.a` via standard C-ABI `extern "C"`
extern "C" {
    fn kova_probe_abi_version() -> i64;
    fn kova_probe_compile_fn(fn_id: i64, inst_count: i64) -> i64;
}

fn main() {
    unsafe {
        let ver = kova_probe_abi_version();
        assert_eq!(ver, 100);

        let h1 = kova_probe_compile_fn(7, 256);
        let h2 = kova_probe_compile_fn(7, 256);
        assert_eq!(h1, h2);
        assert!(h1 != -1 && h1 != -2);
        assert_eq!(kova_probe_compile_fn(1, 0), -1);

        let mut acc: i64 = 0;
        for i in 0..10_000_i64 {
            acc ^= kova_probe_compile_fn(i, 64);
        }
        println!(
            "Spike 3 [Rust Host]: PASS (ver={}, h(7,256)={}, 10k_calls_xor={})",
            ver, h1, acc
        );
    }
}
