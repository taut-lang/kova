use std::env;
use std::path::PathBuf;

fn main() {
    println!("cargo:rerun-if-env-changed=KOVA_LIB_DIR");
    if let Ok(dir) = env::var("KOVA_LIB_DIR") {
        println!("cargo:rustc-link-search=native={dir}");
    } else if let Ok(home) = env::var("HOME") {
        let local_lib = PathBuf::from(home).join(".local").join("lib");
        if local_lib.exists() {
            println!("cargo:rustc-link-search=native={}", local_lib.display());
        }
    }
    println!("cargo:rustc-link-lib=dylib=kova");
}
