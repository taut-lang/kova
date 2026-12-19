"""Zero-dependency Python 3 ctypes binding for `libkova` (Kova C ABI)."""

from __future__ import annotations

import ctypes
import os
import platform
import tempfile
from pathlib import Path


# Must stay 1:1 with `libkova/libkova.taut` (`backend/pipeline/driver.taut::build_target_pack_by_id`):
TARGET_AARCH64_MACOS = 1
TARGET_RISCV32 = 2
TARGET_XTENSA = 3
TARGET_WASM32 = 4
TARGET_X86_64_LINUX = 5
TARGET_X86_64_WIN64 = 6
TARGET_AARCH64_LINUX = 7
TARGET_AARCH64_MACOS_DEBUG = 8
TARGET_RISCV64 = 9
TARGET_AARCH64_WINDOWS = 10
TARGET_X86_64_MACOS = 11
TARGET_ARM32 = 12


def _default_lib_candidates() -> list[Path]:
    ext = {"Darwin": "dylib", "Windows": "dll"}.get(platform.system(), "so")
    lib_name = f"libkova.{ext}" if ext != "dll" else "kova.dll"
    candidates: list[Path] = []
    if env_path := os.environ.get("KOVA_LIB_PATH"):
        candidates.append(Path(env_path))
    candidates.append(Path.home() / ".local" / "lib" / lib_name)
    candidates.append(Path(__file__).resolve().parents[2] / "build" / lib_name)
    candidates.append(Path("/usr/local/lib") / lib_name)
    return candidates


class Kova:
    """Thin, safe wrapper around the Kova shared library (`libkova`)."""

    def __init__(self, lib_path: str | os.PathLike[str] | None = None) -> None:
        if lib_path is not None:
            resolved = Path(lib_path)
        else:
            resolved = next((p for p in _default_lib_candidates() if p.exists()), None)
            if resolved is None:
                raise FileNotFoundError(
                    "Could not locate libkova; set KOVA_LIB_PATH or install to ~/.local/lib/libkova.{dylib,so}"
                )
        lib = ctypes.CDLL(str(resolved))
        self._lib = lib
        c_i64 = ctypes.c_int64
        c_str = ctypes.c_char_p

        lib.kova_abi_version.argtypes = []
        lib.kova_abi_version.restype = c_i64
        lib.kova_verify_all_target_packs.argtypes = []
        lib.kova_verify_all_target_packs.restype = c_i64
        lib.kova_verify_rules_count.argtypes = []
        lib.kova_verify_rules_count.restype = c_i64
        lib.kova_verify_kir_cstr.argtypes = [c_str]
        lib.kova_verify_kir_cstr.restype = c_i64
        lib.kova_compile_kir_file.argtypes = [c_str, c_i64, c_i64, c_str]
        lib.kova_compile_kir_file.restype = c_i64
        lib.kova_compile_file.argtypes = [c_str, c_i64, c_i64, c_str]
        lib.kova_compile_file.restype = c_i64
        lib.kova_build_exe_file.argtypes = [c_str, c_i64, c_i64, c_str, c_str]
        lib.kova_build_exe_file.restype = c_i64
        lib.kova_build_exe_from_file.argtypes = [c_str, c_i64, c_i64, c_str, c_i64, c_str]
        lib.kova_build_exe_from_file.restype = c_i64
        lib.kova_jit_eval_2_i64.argtypes = [c_str, c_str, c_i64, c_i64]
        lib.kova_jit_eval_2_i64.restype = c_i64
        lib.kova_compile_smoke_code_bytes.argtypes = [c_i64, c_i64]
        lib.kova_compile_smoke_code_bytes.restype = c_i64
        lib.kova_compile_kbc_mem.argtypes = [
            ctypes.c_char_p,
            c_i64,
            c_str,
            c_i64,
            ctypes.POINTER(c_i64),
            ctypes.POINTER(c_i64),
        ]
        lib.kova_compile_kbc_mem.restype = c_i64
        lib.kova_free_buf.argtypes = [ctypes.c_void_p, c_i64]
        lib.kova_free_buf.restype = None
        lib.kova_supports_target.argtypes = [c_str]
        lib.kova_supports_target.restype = ctypes.c_int32
        lib.kova_last_error.argtypes = []
        lib.kova_last_error.restype = c_str

    def abi_version(self) -> int:
        return int(self._lib.kova_abi_version())

    def verify_all_target_packs(self) -> int:
        return int(self._lib.kova_verify_all_target_packs())

    def verify_rules_count(self) -> int:
        return int(self._lib.kova_verify_rules_count())

    def verify_kir(self, src: str) -> bool:
        return int(self._lib.kova_verify_kir_cstr(src.encode("utf-8"))) >= 0

    def jit_eval_2_i64(self, src: str, fn_name: str, a0: int, a1: int) -> int:
        return int(
            self._lib.kova_jit_eval_2_i64(
                src.encode("utf-8"), fn_name.encode("utf-8"), int(a0), int(a1)
            )
        )

    def compile_kir_file(
        self, src: str, target_id: int, opt_level: int, out_path: str | os.PathLike[str]
    ) -> int:
        return int(
            self._lib.kova_compile_kir_file(
                src.encode("utf-8"), int(target_id), int(opt_level), str(out_path).encode("utf-8")
            )
        )

    def compile_file(
        self,
        in_path: str | os.PathLike[str],
        target_id: int,
        opt_level: int,
        out_path: str | os.PathLike[str],
    ) -> int:
        return int(
            self._lib.kova_compile_file(
                str(in_path).encode("utf-8"),
                int(target_id),
                int(opt_level),
                str(out_path).encode("utf-8"),
            )
        )

    def supports_target(self, target: str | None) -> bool:
        if target is None:
            return bool(self._lib.kova_supports_target(None))
        return bool(self._lib.kova_supports_target(target.encode("utf-8")))

    def last_error(self) -> str:
        raw = self._lib.kova_last_error()
        return raw.decode("utf-8", errors="replace") if raw else ""

    def compile_kbc_mem(
        self, kbc_or_kir: bytes | str, target: str, opt_level: int = 2
    ) -> bytes:
        data = kbc_or_kir.encode("utf-8") if isinstance(kbc_or_kir, str) else bytes(kbc_or_kir)
        out_ptr = ctypes.c_int64(0)
        out_len = ctypes.c_int64(0)
        rc = int(
            self._lib.kova_compile_kbc_mem(
                data,
                len(data),
                target.encode("utf-8"),
                int(opt_level),
                ctypes.byref(out_ptr),
                ctypes.byref(out_len),
            )
        )
        if rc != 0:
            raise RuntimeError(f"kova_compile_kbc_mem failed (rc={rc}): {self.last_error()}")
        try:
            if out_ptr.value == 0 or out_len.value < 0:
                raise RuntimeError("kova_compile_kbc_mem returned null buffer")
            return ctypes.string_at(out_ptr.value, out_len.value)
        finally:
            if out_ptr.value != 0:
                self._lib.kova_free_buf(ctypes.c_void_p(out_ptr.value), out_len.value)


if __name__ == "__main__":
    kova = Kova()
    ver = kova.abi_version()
    packs = kova.verify_all_target_packs()
    rules = kova.verify_rules_count()
    assert ver >= 710, f"unexpected ABI version {ver}"
    assert packs >= 5, f"expected >= 5 verified target packs, got {packs}"
    assert rules >= 14, f"expected >= 14 proved Track-B rules, got {rules}"

    kir = (
        'module "py_demo"\n'
        "fn @mac(i64, i64) -> (i64) cc(c) {\n"
        "entry(i64 %a, i64 %b):\n"
        "    %p = mul.i64 %a, %b\n"
        "    %s = add.i64 %p, %a\n"
        "    ret %s\n"
        "}\n"
    )
    assert kova.verify_kir(kir)
    jit_val = kova.jit_eval_2_i64(kir, "mac", 7, 11)
    assert jit_val == 84, f"expected 7*11+7=84, got {jit_val}"

    with tempfile.TemporaryDirectory(prefix="kova_py_") as td:
        out_obj = Path(td) / "mac_rv64.o"
        rc = kova.compile_kir_file(kir, TARGET_RISCV64, 2, out_obj)
        assert rc >= 0 and out_obj.exists() and out_obj.stat().st_size > 128
        rv64_bytes = out_obj.read_bytes()
        assert rv64_bytes[:4] == b"\x7fELF" and int.from_bytes(rv64_bytes[18:20], "little") == 243

        out_win64 = Path(td) / "mac_win64.obj"
        rc_w64 = kova.compile_kir_file(kir, TARGET_X86_64_WIN64, 2, out_win64)
        assert rc_w64 >= 60 and out_win64.exists()
        w64_bytes = out_win64.read_bytes()
        assert int.from_bytes(w64_bytes[0:2], "little") == 0x8664

        # Wave 8A: zero-temp-file `compile_kbc_mem` + byte-for-byte parity with `compile_file`!
        in_kir = Path(td) / "mac.kir"
        in_kir.write_text(kir, encoding="utf-8")
        out_a64 = Path(td) / "mac_a64.o"
        rc_a64 = kova.compile_file(in_kir, 1, 2, out_a64)
        assert rc_a64 > 256
        mem_a64 = kova.compile_kbc_mem(kir, "aarch64-macos", 2)
        assert mem_a64 == out_a64.read_bytes(), "compile_kbc_mem must match compile_file byte-for-byte!"

        mem_a64_linux = kova.compile_kbc_mem(kir, "aarch64-linux", 2)
        assert mem_a64_linux[:4] == b"\x7fELF" and int.from_bytes(mem_a64_linux[18:20], "little") == 183

        try:
            kova.compile_kbc_mem(kir, "bogus-target", 2)
            raise AssertionError("expected bogus-target to raise")
        except RuntimeError as exc:
            assert "unsupported target" in str(exc)

        # Wave 10: `kova_supports_target` must not mutate `kova_last_error()`!
        saved_err = kova.last_error()
        assert "unsupported target" in saved_err
        assert kova.supports_target("aarch64-macos") is True
        assert kova.supports_target("x86_64-linux") is True
        assert kova.supports_target("x86_64-windows") is True
        assert kova.supports_target("aarch64-windows") is True
        assert kova.supports_target("bogus-target") is False
        assert kova.supports_target(None) is False
        assert kova.last_error() == saved_err

    print(
        f"PYTHON libkova BINDING PASS: abi_v={ver}, packs={packs}, rules={rules}, "
        f"MAP_JIT mac(7,11)={jit_val}, compile_kbc_mem parity ({len(mem_a64)}B) OK!"
    )
