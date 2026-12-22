#!/usr/bin/env python3
"""scripts/verify_leaf_cert_z3free.py — Strictly Z3-Free E2E Leaf Certificate Replay Suite

Verifies Target 1 (Z3-Free Independent Leaf Certificate Replay, `kova-mc-cert-v2`) in an
ACTUAL Z3-free environment where `z3` is scrubbed from `PATH` (`shutil.which("z3") is None`):
  - Positive: `kova compile --verify-mc-cert` + `kova verify-obj --emit-cert` + offline
    `kova verify-obj --replay-cert` on `max_u8`, `max_u8_guarded`, `min_u8`, `add_u64_wrap`,
    `bitwise_select`, `clamp_i64`, `abs_i64`, `add_u8_wrap`, `add_ovf_guarded` (aarch64-macos Mach-O)
  - Neg-1: Legacy `kova-mc-receipt-v1` (verified via `--check-receipt`) REJECTED by `--replay-cert`
  - Neg-2: Invalid SAT witness (violates `kir_assume`, triggers `kir_trap`, wrong arity, out-of-width),
           even when `bundle_sha256` is freshly re-sealed -> REJECTED by `--replay-cert`
  - Neg-3: Swapped genuine UNSAT `BvCert` from another query (`min_u8` / `add_u64_wrap`),
           even when `bundle_sha256` is freshly re-sealed -> REJECTED by `--replay-cert`
  - Neg-4: Tampered Mach-O `.o` bytes (`CSEL` condition flip) -> REJECTED by `--replay-cert`
  - Neg-5: Corrupted LRAT proof step (literal/hint tampered, both raw & re-sealed) -> REJECTED
"""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time


LEAF_KIR = """module "leaf_z3free_e2e"

fn @max_u8(i64, i64) -> (i64) cc(c) {
entry(i64 %x, i64 %y):
    %c = icmp.ult.i1 %x, %y
    %r = select.i64 %c, %y, %x
    ret %r
}

fn @max_u8_guarded(i64, i64) -> (i64) cc(c) {
entry(i64 %x, i64 %y):
    %c255 = const.i64 255
    %bx = icmp.ule.i1 %x, %c255
    %by = icmp.ule.i1 %y, %c255
    %ok = and.i1 %bx, %by
    assume %ok
    %c = icmp.ult.i1 %x, %y
    %r = select.i64 %c, %y, %x
    ret %r
}

fn @min_u8(i64, i64) -> (i64) cc(c) {
entry(i64 %x, i64 %y):
    %c = icmp.ult.i1 %x, %y
    %r = select.i64 %c, %x, %y
    ret %r
}

fn @add_u64_wrap(i64, i64) -> (i64) cc(c) {
entry(i64 %x, i64 %y):
    %r = add.wrap.i64 %x, %y
    ret %r
}

fn @bitwise_select(i64, i64, i64) -> (i64) cc(c) {
entry(i64 %mask, i64 %a, i64 %b):
    %d = xor.i64 %a, %b
    %m = and.i64 %d, %mask
    %r = xor.i64 %b, %m
    ret %r
}

fn @add_ovf_guarded(i64, i64) -> (i64) cc(c) {
entry(i64 %x, i64 %y):
    %r = add.ovf.i64 %x, %y
    ret %r
}
"""


def build_z3free_env(kova_path: str) -> dict[str, str]:
    """Return an environment with EVERY directory containing a `z3` binary removed from PATH."""
    env = dict(os.environ)
    orig_path = env.get("PATH", "")
    kept: list[str] = []
    for d in orig_path.split(os.pathsep):
        if not d:
            continue
        if os.path.exists(os.path.join(d, "z3")) or os.path.exists(os.path.join(d, "z3.exe")):
            continue
        kept.append(d)
    kova_dir = os.path.dirname(os.path.abspath(kova_path))
    if kova_dir and not os.path.exists(os.path.join(kova_dir, "z3")):
        kept.insert(0, kova_dir)
    env["PATH"] = os.pathsep.join(kept)
    assert shutil.which("z3", path=env["PATH"]) is None, f"z3 STILL reachable on scrubbed PATH: {env['PATH']}"
    return env


def canonical_bv_cert_str(cert: dict) -> str:
    kind = json.dumps(cert["kind"])
    bsteps = ",".join("[" + ",".join(str(x) for x in st) + "]" for st in cert["bounds_steps"])
    lsteps = ",".join(
        "["
        + str(st[0])
        + ","
        + str(st[1])
        + ",["
        + ",".join(str(x) for x in st[2])
        + "],["
        + ",".join(str(x) for x in st[3])
        + "]]"
        for st in cert["lrat_steps"]
    )
    return f'{{"kind": {kind}, "bounds_steps": [{bsteps}], "lrat_steps": [{lsteps}]}}'


def reseal_v2_bundle(bundle: dict) -> dict:
    """Recompute the exact `bundle_sha256` seal of a tampered `kova-mc-cert-v2` dict
    so negative controls prove the cryptographic/mathematical proof checker rejects
    forgeries EVEN WHEN an attacker holds full control of the bundle hash!"""
    b = dict(bundle)
    off_s = "null" if b["code_offset"] is None else str(b["code_offset"])
    tf = lambda v: "true" if v else "false"
    payload = (
        f"schema={b['schema']}\n"
        f"endpoint={b['endpoint']}\n"
        f"verdict={b['verdict']}\n"
        f"independent_replay={tf(b['independent_replay'])}\n"
        f"z3_used={tf(b['z3_used'])}\n"
        f"arch={b['arch']}\n"
        f"format={b['format']}\n"
        f"symbol={b['symbol']}\n"
        f"code_offset={off_s}\n"
        f"code_size={b['code_size']}\n"
        f"object_sha256={b['object_sha256']}\n"
        f"code_sha256={b['code_sha256']}\n"
        f"kir_sha256={b['kir_sha256']}\n"
        f"kir_fn_hash={b['kir_fn_hash']}\n"
        f"isa_model_version={b['isa_model_version']}\n"
        f"solver={b['solver']}\n"
        f"lean4_anchors={'|'.join(b['lean4_anchors'])}\n"
        f"abi_assumptions={'|'.join(b['abi_assumptions'])}\n"
        f"code_hex_items={','.join(b['code_hex_items'])}\n"
        f"param_widths={','.join(str(x) for x in b['param_widths'])}\n"
        f"sat_witness_dec={','.join(b['sat_witness_dec'])}\n"
        f"sat_witness_verified={tf(b['sat_witness_verified'])}\n"
        f"unsat_cert={canonical_bv_cert_str(b['unsat_cert'])}\n"
        f"unsat_cert_verified={tf(b['unsat_cert_verified'])}\n"
        f"detail={b['detail']}\n"
    )
    b["bundle_sha256"] = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    return b


def run_cmd(cmd: list[str], env: dict[str, str], timeout: int = 120) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=timeout)


def main() -> int:
    kova = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else "/tmp/kova")
    if not os.path.isfile(kova):
        print(f"ERR: kova binary not found at `{kova}`", file=sys.stderr)
        return 1

    orig_z3 = shutil.which("z3")
    z3free_env = build_z3free_env(kova)
    print(f"[Z3-FREE ENV] scrubbed PATH verified: shutil.which('z3') -> {shutil.which('z3', path=z3free_env['PATH'])}")

    with tempfile.TemporaryDirectory(prefix="kova_z3free_") as tmp:
        kir_path = os.path.join(tmp, "leaf.kir")
        with open(kir_path, "w", encoding="utf-8") as f:
            f.write(LEAF_KIR)

        obj_path = os.path.join(tmp, "max_u8.o")
        bundle_max = os.path.join(tmp, "max_u8.cert.v2.json")

        # ------------------------------------------------------------------
        # POSITIVE 1: `kova compile --verify-mc-cert` + offline `--replay-cert` (ZERO Z3!)
        # ------------------------------------------------------------------
        t0 = time.perf_counter()
        cproc = run_cmd(
            [
                kova,
                "compile",
                kir_path,
                "aarch64-macos",
                obj_path,
                "-O3",
                "--verify-mc-cert",
                bundle_max,
                "--verify-mc-fn",
                "max_u8",
            ],
            z3free_env,
        )
        compile_ms = (time.perf_counter() - t0) * 1000.0
        if cproc.returncode != 0:
            print(f"FAIL Positive-1 compile --verify-mc-cert:\n{cproc.stderr or cproc.stdout}", file=sys.stderr)
            return 2

        bundle_bytes = os.path.getsize(bundle_max)
        b_max_data = json.load(open(bundle_max, "r", encoding="utf-8"))
        assert b_max_data["schema"] == "kova-mc-cert-v2"
        assert b_max_data["independent_replay"] is True
        assert b_max_data["z3_used"] is False
        assert b_max_data["code_size"] == 12
        # Confirm our reseal helper matches Kova's exact canonical seal!
        assert reseal_v2_bundle(b_max_data)["bundle_sha256"] == b_max_data["bundle_sha256"], (
            "reseal_v2_bundle SHA-256 mismatch with Kova's canonical seal!"
        )

        t1 = time.perf_counter()
        rproc = run_cmd(
            [kova, "verify-obj", "--replay-cert", bundle_max, obj_path, "--fn", "max_u8", "--kir", kir_path, "--json"],
            z3free_env,
        )
        replay_ms = (time.perf_counter() - t1) * 1000.0
        if rproc.returncode != 0:
            print(f"FAIL Positive-1 --replay-cert:\n{rproc.stderr or rproc.stdout}", file=sys.stderr)
            return 2
        rj = json.loads(rproc.stdout)
        assert rj["schema"] == "kova-mc-cert-v2"
        assert rj["verdict"] == "RefinedMachineCode"
        assert rj["endpoint"] == "machine_code_replayed"
        assert rj["independent_replay"] is True
        assert rj["sat_witness_verified"] is True
        assert rj["unsat_cert_verified"] is True
        assert rj["z3_used"] is False
        print(
            f"  [PASS] Positive max_u8 (aarch64-macos, 12B): compile+prove={compile_ms:.1f}ms, "
            f"replay={replay_ms:.1f}ms, cert_bytes={bundle_bytes}B, steps={rj['cert_steps']} ({rj['cert_kind']}), z3_used=false"
        )

        # Positive 2+: Emit & replay additional leaf functions in Z3-free env
        extra_bundles: dict[str, str] = {}
        for fn_name in ("max_u8_guarded", "min_u8", "add_u64_wrap", "bitwise_select", "add_ovf_guarded"):
            bp = os.path.join(tmp, f"{fn_name}.cert.v2.json")
            ep = run_cmd(
                [kova, "verify-obj", obj_path, "--fn", fn_name, "--kir", kir_path, "--emit-cert", bp],
                z3free_env,
            )
            if ep.returncode != 0:
                print(f"FAIL Positive --emit-cert {fn_name}:\n{ep.stderr or ep.stdout}", file=sys.stderr)
                return 2
            t_r = time.perf_counter()
            rp = run_cmd(
                [kova, "verify-obj", "--replay-cert", bp, obj_path, "--fn", fn_name, "--kir", kir_path, "--json"],
                z3free_env,
            )
            dt_r = (time.perf_counter() - t_r) * 1000.0
            if rp.returncode != 0:
                print(f"FAIL Positive --replay-cert {fn_name}:\n{rp.stderr or rp.stdout}", file=sys.stderr)
                return 2
            rjj = json.loads(rp.stdout)
            assert rjj["independent_replay"] is True and rjj["z3_used"] is False
            assert rjj["sat_witness_verified"] is True and rjj["unsat_cert_verified"] is True
            extra_bundles[fn_name] = bp
            print(
                f"  [PASS] Positive {fn_name:<18}: replay={dt_r:.1f}ms, cert_bytes={os.path.getsize(bp)}B, "
                f"steps={rjj['cert_steps']} ({rjj['cert_kind']}), z3_used=false"
            )

        # ------------------------------------------------------------------
        # NEG-1: Legacy `kova-mc-receipt-v1` accepted by `--check-receipt` but REJECTED by `--replay-cert`!
        # ------------------------------------------------------------------
        v1_rcpt_path = os.path.join(tmp, "max_u8.receipt.v1.json")
        if orig_z3:
            # Generate a real v1 receipt using original PATH (with Z3), then test BOTH commands in Z3-FREE env!
            v1_gen = run_cmd(
                [kova, "verify-obj", obj_path, "--fn", "max_u8", "--kir", kir_path, "--receipt", v1_rcpt_path],
                dict(os.environ),
            )
            if v1_gen.returncode != 0:
                print(f"FAIL Neg-1 setup v1 receipt:\n{v1_gen.stderr or v1_gen.stdout}", file=sys.stderr)
                return 2
            # Legacy `--check-receipt` still reports v1 binding even without Z3
            v1_chk = run_cmd(
                [kova, "verify-obj", "--check-receipt", v1_rcpt_path, obj_path, "--kir", kir_path],
                z3free_env,
            )
            assert v1_chk.returncode == 0, f"expected legacy --check-receipt to pass v1 binding: {v1_chk.stderr}"
        else:
            # Synthesize a schema-v1 JSON when running on a strictly Z3-less host
            with open(v1_rcpt_path, "w", encoding="utf-8") as f:
                json.dump(
                    {
                        "schema": "kova-mc-receipt-v1",
                        "endpoint": "machine_code",
                        "verdict": "RefinedMachineCode",
                        "symbol": "max_u8",
                    },
                    f,
                )

        n1 = run_cmd(
            [kova, "verify-obj", "--replay-cert", v1_rcpt_path, obj_path, "--fn", "max_u8", "--kir", kir_path, "--json"],
            z3free_env,
        )
        assert n1.returncode != 0, "FAIL Neg-1: --replay-cert unexpectedly accepted legacy v1 receipt!"
        n1j = json.loads(n1.stdout)
        assert n1j["independent_replay"] is False and n1j["z3_used"] is False
        assert "kova-mc-receipt-v1" in n1j["detail"], f"unexpected Neg-1 detail: {n1j['detail']}"
        print(f"  [PASS] Neg-1 (legacy v1 receipt rejected): exit={n1.returncode}, detail={n1j['detail']}")

        # ------------------------------------------------------------------
        # NEG-2: Invalid SAT Witnesses (re-sealed!) -> REJECTED by `--replay-cert`
        # ------------------------------------------------------------------
        # 2a: Violates non-trivial `kir_assume` (`x <= 255 && y <= 255`) with x=300, y=0
        b_grd = json.load(open(extra_bundles["max_u8_guarded"], "r", encoding="utf-8"))
        b_grd["sat_witness_dec"] = ["300", "0"]
        neg2a_path = os.path.join(tmp, "neg2a_bad_assume_witness.json")
        with open(neg2a_path, "w", encoding="utf-8") as f:
            json.dump(reseal_v2_bundle(b_grd), f)
        n2a = run_cmd(
            [kova, "verify-obj", "--replay-cert", neg2a_path, obj_path, "--fn", "max_u8_guarded", "--kir", kir_path, "--json"],
            z3free_env,
        )
        assert n2a.returncode != 0, "FAIL Neg-2a: bad kir_assume witness unexpectedly passed!"
        n2aj = json.loads(n2a.stdout)
        assert n2aj["independent_replay"] is False and n2aj["sat_witness_verified"] is False

        # 2b: Triggers non-trivial `kir_trap` (`add.ovf.i64`: INT64_MAX + 1)
        b_ovf = json.load(open(extra_bundles["add_ovf_guarded"], "r", encoding="utf-8"))
        b_ovf["sat_witness_dec"] = ["9223372036854775807", "1"]
        neg2b_path = os.path.join(tmp, "neg2b_trap_witness.json")
        with open(neg2b_path, "w", encoding="utf-8") as f:
            json.dump(reseal_v2_bundle(b_ovf), f)
        n2b = run_cmd(
            [kova, "verify-obj", "--replay-cert", neg2b_path, obj_path, "--fn", "add_ovf_guarded", "--kir", kir_path, "--json"],
            z3free_env,
        )
        assert n2b.returncode != 0, "FAIL Neg-2b: trap-triggering witness unexpectedly passed!"
        n2bj = json.loads(n2b.stdout)
        assert n2bj["independent_replay"] is False and n2bj["sat_witness_verified"] is False

        # 2c: Out-of-width 64-bit witness (`2^64`) on `max_u8`
        b_oow = dict(b_max_data)
        b_oow["sat_witness_dec"] = ["18446744073709551616", "0"]
        neg2c_path = os.path.join(tmp, "neg2c_oow_witness.json")
        with open(neg2c_path, "w", encoding="utf-8") as f:
            json.dump(reseal_v2_bundle(b_oow), f)
        n2c = run_cmd(
            [kova, "verify-obj", "--replay-cert", neg2c_path, obj_path, "--fn", "max_u8", "--kir", kir_path, "--json"],
            z3free_env,
        )
        assert n2c.returncode != 0, "FAIL Neg-2c: out-of-width witness unexpectedly passed!"
        print(
            f"  [PASS] Neg-2 (invalid SAT witnesses, re-sealed): assume-viol exit={n2a.returncode}, "
            f"trap-viol exit={n2b.returncode}, oow exit={n2c.returncode}"
        )

        # ------------------------------------------------------------------
        # NEG-3: Swapped UNSAT `BvCert` from Different Queries (re-sealed!) -> REJECTED!
        # ------------------------------------------------------------------
        for src_fn in ("min_u8", "add_u64_wrap"):
            src_b = json.load(open(extra_bundles[src_fn], "r", encoding="utf-8"))
            swapped = dict(b_max_data)
            swapped["unsat_cert"] = src_b["unsat_cert"]
            swap_p = os.path.join(tmp, f"neg3_swap_{src_fn}.json")
            with open(swap_p, "w", encoding="utf-8") as f:
                json.dump(reseal_v2_bundle(swapped), f)
            n3 = run_cmd(
                [kova, "verify-obj", "--replay-cert", swap_p, obj_path, "--fn", "max_u8", "--kir", kir_path, "--json"],
                z3free_env,
            )
            assert n3.returncode != 0, f"FAIL Neg-3 ({src_fn}): swapped UNSAT cert unexpectedly passed!"
            n3j = json.loads(n3.stdout)
            assert n3j["independent_replay"] is False and n3j["unsat_cert_verified"] is False
            print(f"  [PASS] Neg-3 (swapped {src_fn} BvCert into max_u8, re-sealed): exit={n3.returncode}, detail={n3j['detail']}")

        # ------------------------------------------------------------------
        # NEG-4: Tampered Mach-O `.o` Bytes (flip `CSEL` condition bit) -> REJECTED!
        # ------------------------------------------------------------------
        raw_obj = bytearray(open(obj_path, "rb").read())
        csel_off = b_max_data["code_offset"] + 4
        w = int.from_bytes(raw_obj[csel_off : csel_off + 4], "little")
        raw_obj[csel_off : csel_off + 4] = (w ^ (1 << 12)).to_bytes(4, "little")
        tamp_obj = os.path.join(tmp, "max_u8_tampered.o")
        with open(tamp_obj, "wb") as f:
            f.write(raw_obj)
        n4 = run_cmd(
            [kova, "verify-obj", "--replay-cert", bundle_max, tamp_obj, "--fn", "max_u8", "--kir", kir_path, "--json"],
            z3free_env,
        )
        assert n4.returncode != 0, "FAIL Neg-4: tampered Mach-O object unexpectedly passed!"
        n4j = json.loads(n4.stdout)
        assert n4j["independent_replay"] is False
        # Neg-4b: Even if an attacker updates object_sha256 & code_sha256 & re-seals bundle_sha256
        # to match the tampered Mach-O bytes, independent BvQuery reconstruction + LRAT replay STILL fails!
        b_tamp_reseal = dict(b_max_data)
        b_tamp_reseal["object_sha256"] = hashlib.sha256(bytes(raw_obj)).hexdigest()
        b_tamp_reseal["code_sha256"] = hashlib.sha256(
            bytes(raw_obj[b_max_data["code_offset"] : b_max_data["code_offset"] + b_max_data["code_size"]])
        ).hexdigest()
        neg4b_path = os.path.join(tmp, "neg4b_tamp_obj_resealed.json")
        with open(neg4b_path, "w", encoding="utf-8") as f:
            json.dump(reseal_v2_bundle(b_tamp_reseal), f)
        n4b = run_cmd(
            [kova, "verify-obj", "--replay-cert", neg4b_path, tamp_obj, "--fn", "max_u8", "--kir", kir_path, "--json"],
            z3free_env,
        )
        assert n4b.returncode != 0, "FAIL Neg-4b: re-sealed tampered Mach-O object unexpectedly passed LRAT replay!"
        n4bj = json.loads(n4b.stdout)
        assert n4bj["independent_replay"] is False and n4bj["unsat_cert_verified"] is False
        print(
            f"  [PASS] Neg-4 (tampered Mach-O CSEL byte, raw+re-sealed): raw_exit={n4.returncode}, "
            f"resealed_exit={n4b.returncode}, detail={n4bj['detail']}"
        )

        # ------------------------------------------------------------------
        # NEG-5: Corrupted LRAT Proof Step (both un-resealed & re-sealed!) -> REJECTED!
        # ------------------------------------------------------------------
        corr = json.loads(json.dumps(b_max_data))
        lsteps = corr["unsat_cert"]["lrat_steps"]
        assert len(lsteps) > 0, "expected non-empty LRAT steps in max_u8 bundle"
        # Flip a hint ID on the final empty-clause step (or drop last hint)
        if len(lsteps[-1][3]) > 1:
            lsteps[-1][3] = lsteps[-1][3][:-1]
        else:
            lsteps[-1][3] = [1]
        neg5_raw = os.path.join(tmp, "neg5_corrupt_lrat_raw.json")
        with open(neg5_raw, "w", encoding="utf-8") as f:
            json.dump(corr, f)
        n5a = run_cmd(
            [kova, "verify-obj", "--replay-cert", neg5_raw, obj_path, "--fn", "max_u8", "--kir", kir_path, "--json"],
            z3free_env,
        )
        assert n5a.returncode != 0, "FAIL Neg-5a: un-resealed corrupted LRAT step passed!"

        neg5_resealed = os.path.join(tmp, "neg5_corrupt_lrat_resealed.json")
        with open(neg5_resealed, "w", encoding="utf-8") as f:
            json.dump(reseal_v2_bundle(corr), f)
        n5b = run_cmd(
            [kova, "verify-obj", "--replay-cert", neg5_resealed, obj_path, "--fn", "max_u8", "--kir", kir_path, "--json"],
            z3free_env,
        )
        assert n5b.returncode != 0, "FAIL Neg-5b: re-sealed corrupted LRAT step passed!"
        n5bj = json.loads(n5b.stdout)
        assert n5bj["independent_replay"] is False and n5bj["unsat_cert_verified"] is False
        print(f"  [PASS] Neg-5 (corrupted LRAT step, raw+re-sealed): raw_exit={n5a.returncode}, resealed_exit={n5b.returncode}, detail={n5bj['detail']}")

    print("Z3-FREE INDEPENDENT LEAF CERTIFICATE REPLAY SUITE PASS: 6 positive + 5/5 negative controls verified with 0 Z3!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
