#!/usr/bin/env python3
"""scripts/verify_lean4.py — Independent Lean 4 Kernel Audit for Kova Encoders & Rule Prover

Exports Lean 4 theorem suites via `taut check --export-lean4` for all Kova ISA
encoders, rule prover, and formal proof modules, verifies every certificate with
`taut verify-proofs --solver lean4` and audits `#print axioms` in parallel across
isolated temp dirs (LPT-scheduled so the largest modules start immediately) to
confirm 0 errors, 0 `sorry`, and 0 disallowed axioms.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

MODULES = [
    ("target/aarch64/aarch64.taut", 895),
    ("target/riscv32/riscv32.taut", 27),
    ("target/riscv64/riscv64.taut", 294),
    ("target/xtensa/xtensa.taut", 144),
    ("target/x86_64/x86_64.taut", 133),
    ("target/x86_32/x86_32.taut", 103),
    ("target/arm32/arm32.taut", 75),
    ("verify/rule_prover.taut", 720),
    ("ir/abstract_proofs.taut", 10),
    ("opt/proofs/opt_proofs.taut", 175),
    ("backend/obj/proofs/obj_proofs.taut", 190),
    ("backend/runtime/proofs/rt_proofs.taut", 35),
    ("backend/emit/a64/proofs/uxtw_proofs.taut", 130),
    ("mod_wasm/proofs/wasm_proofs.taut", 26),
]

STANDALONE_LEAN_MODULES = [
    (
        "opt/proofs/divconst_lean4.lean",
        "KovaDivConst",
        [
            "udiv_pow2_sound",
            "urem_pow2_sound",
            "udiv_big_sound",
            "urem_big_sound",
            "udiv_magic_sound",
            "udiv_magic_add_mid",
            "udiv_magic_add_sound",
            "urem_from_udiv_sound",
            "sdiv_int_min_sound",
            "sdiv_neg_divisor_sound",
            "sdiv_pow2_sound",
            "sdiv_magic_pos_sound",
            "sdiv_magic_neg_sound",
            "srem_from_sdiv_sound",
            "sdiv_magic_pos_machine_sound",
            "sdiv_magic_neg_machine_sound",
        ],
    ),
    (
        "proofs/lean4/KovaMetatheory.lean",
        "KovaMetatheory",
        [
            "macho_subsections_always_set",
            "macho_text_align_log2_bounds",
            "macho_text_align_covers_req",
            "macho_aligned_subsection_addr",
            "macho_hidden_weak_encodes_pext",
            "macho_public_weak_encodes_auto_hide",
            "macho_local_never_weak",
            "macho_nlist_satisfies_no_dyld_weak_leak",
            "macho_raw_weak_def_rejected",
            "macho_desc_flags_disjoint",
            "three_tier_layout_enforces_p001",
            "trap_dedup_preserves_semantics",
            "coalesce_non_interfering_preserves_semantics",
            "copy_forward_preserves_semantics",
            "trap_only_call_never_clobbers_live_out",
            "cold_call_split_preserves_hot_loop_state",
            "loop_spill_weight_dominates_cold_block",
            "deeper_loop_weight_strictly_larger",
            "licm_hoist_pure_preserves_semantics",
            "rodata_load_cse_preserves_semantics",
            "const_arg_jump_thread_preserves_semantics",
            "absorbing_and_select_false",
            "zext32_of_zero_extended_32_elision_sound",
            "trunc32_of_low32_consumer_elision_sound",
            "macho_reloc_word_roundtrip",
            "macho_rel32_subtractor_word_fields",
            "macho_rel32_unsigned_word_fields",
            "macho_rel32_pair_valid",
            "macho_rel32_rejects_mismatched_addr",
            "macho_rel32_rejects_undef_base",
            "macho_rel32_rejects_reversed_order",
            "macho_rel32_rejects_length_mismatch",
            "macho_rel32_displacement_exact_and_aslr_invariant",
            "macho_arm64_got_load_pair_fields",
            "direct_indirect_call_preserves_target_reg",
            "slot_addr_add_fold_sound",
            "a64_scaled_idx_addr_exact",
            "a64_ldp_rejects_dup_dest",
            "a64_ldp_rejects_base_clobber_rt1",
            "a64_ldp_rejects_base_clobber_rt2",
            "a64_pair_off_rejects_oor_and_unaligned",
            "a64_ldp_pair_seq_equiv",
            "a64_stp_adjacent_slices_disjoint",
            "a64_fp_rel_stack_pair_addr_exact",
            "zext32_multidef_fixpoint_sound",
            "multidef_copy_elim_sound",
            "three_tier_cold_region_preserves_p001",
            "switch_weighted_mid_progress",
            "switch_unsigned_range_iff_signed",
            "switch_shifted_key_equiv",
            "trunc_of_mask_sound",
            "narrow32_bitop_u32_sound",
            "narrow32_icmp_u32_sound",
            "narrow32_icmp_signed_unsound",
            "rot32_mask_strip_sound",
            "bool_zext_combine_icmp_sound",
            "sroa_split_i64_to_2xi32_le_sound",
            "branch_dead_slot_store_sink_sound",
            "unsigned_extreme_icmp_tautology",
            "multi_value_diamond_csel_equiv",
            "a64_csinc_xzr_const1_sound",
            "a64_shifted_imm12_sound",
            "multi_block_loop_rotation_equiv",
            "cold_block_sink_preserves_hot_fallthrough",
            "cabi_gc_preserves_decls",
            "k7_ir_remap_fail_closed_no_stale_alias",
            "k7_range_fusion_const_edge_sound",
            "k7_phi_const_edge_copy_sound",
            "k7_recurrence_callee_saved_zero_copy",
            "k7_inner_loop_cold_detour_tier_order",
            "k7_r1_unsigned_conj_span_sound",
            "k7_r1_range_b2_pure_preserves_traps",
            "k8_active_pinned_reg_iff",
            "k8_loop_preheader_preserves_entry_and_latch",
            "k8_join_phi_stride_cursor_invariant",
            "k8_cold_loop_header_never_sunk",
            "k8_hot_remat_evict_cold_strict_saving",
            "k8_correlated_icmp_implies_sound",
            "k8_ret_slot_non_poison_monotone",
            "k8_shared_epilog_strict_byte_savings",
            "k8_r2_xor_not_eon_bv64",
            "k8_r2_single_bit_and_icmp_zero_bv64",
            "k8_r3_tailcall_non_poison_sound",
            "k8_r3_cold_split_eviction_preserves_valid_reg",
            "k9_postdom_trap_kahn_acyclic",
            "k9_all_preds_cold_never_sinks_loop",
            "k9_a64_csw_defer_copy_sound",
            "k9_licm_direct_preheader_sound",
            "k9_licm_static_data_bounds_sound",
            "k9_a64_shift_mask_redundant_bv64",
            "k9_a64_shift_mask_redundant_bv32",
            "k9_a64_shift_ext_redundant_bv64",
            "k9_a64_stp_regs_sound",
            "k9_large_memset_libc_delegate_safe",
            "ir0a_kbc_header_flags_sound",
            "ir0a_switch_key_in_domain_i8_sound",
            "ir0a_switch_norm_iff_sext_width",
            "ir0a_switch_norm_iff_sext_bv64",
            "ir0a_sw_span_and_gap_bounds_sound",
            "ir0a_kmir_cache_hit_requires_abi_parity",
            "ir0a_simt_ptx_reg_injective",
            "ir0a_simt_rejects_ptr_params",
            "ir1a_obj_align_up_exact",
            "ir1a_coff_sec_align_chars_exact",
            "ir1a_stack_realign_and_mask_bv64",
            "ir1a_opt_tv_refinement_sound",
            "ir1a_cold_tail_merge_strictly_profitable",
            "ir1a_cold_tail_blk_merge_safe_sound",
            "ir1a_step2_cold_split_live_range_beneficial_sound",
            "ir1a_step2_cold_csr_demote_beneficial_sound",
            "ir1a_step2_cold_split_120bit_mask_sound",
            "ir1a_step2_x64_tls_gd_dlopen_safe",
            "a64_tls_desc_dlopen_safe",
            "a64_tls_desc_clobber_subset_call",
            "k2_k3_ra_copy_reuse_src_safe_sound",
            "k3_sroa_subrange_and_slice_sound",
            "k3_sdse_chunk_galois_sound",
            "k3_mem_store_subsumes_sound",
            "k2_thinlto_import_safety_sound",
            "b3_switch_trampoline_fwd_sound",
            "b3_escaping_param_thread_sound",
            "b3_cold_slot_sink_sound",
            "b3_readonly_loop_memfact_sound",
            "b3_licm_pure_prefix_sound",
            "b3_schoolbook_umulh64_sound",
            "k2_thinlto_global_ref_export_sound",
            "k2_thinlto_global_remap_zero_dup_sound",
            "a64_leaf_max_u8_refines_and_swap_refuted",
            "a64_leaf_clamp_i64_refines",
            "x64_leaf_max_u8_refines_and_swap_refuted",
            "x64_leaf_clamp_i64_refines",
            "mc_receipt_endpoint_monotonicity_and_fail_closed",
            "rv_select_diamond_clobber_sound",
            "win64_realign_seh_frame_sound",
            "winarm64_realign_seh_frame_sound",
            "rev1a_simt_bitwidth_symmetry",
            "rev1a_rv32_fcvt_unsigned_rs2_exact",
            "rev1a_xtensa_checked_mem_disp_sound",
            "rev1a_narrow_bv_signed_ovf_and_sdiv_trap_iff",
            "rev1a_leaf_mc_kahn_dag_acyclic_sound",
            "elf32_r_info_and_thumb_lsb_sound",
            "rv32_li_hi20_lo12_bv32_exact",
            "thumb2_movw_movt_and_cbz_bitpack_exact",
            "kova_watchdog_classify_z3_outcome_fail_closed",
            "kova_watchdog_classify_verdict_fail_closed",
            "kova_watchdog_needs_diagnostic_fail_closed",
            "x64_sys_cr_rex_and_mem_modrm_sound",
            "x86_32_non_rex_modrm_sib_roundtrip",
            "x86_32_cdecl_frame_and_em386_reloc_sound",
        ],
    ),
    (
        "proofs/lean4/KovaOptimality.lean",
        "KovaOptimality",
        [
            "kova_par_move_lower_bound_m_plus_c",
            "kova_cc_two_caller_swap_min_3ab",
            "kova_cc_two_caller_swap_attained",
            "kova_cc_bipartite_assign_lower_bound",
            "kova_cc_bipartite_opt_bracket",
            "a64_bic_orn_eon_bv64_equiv",
            "a64_bic_orn_eon_bv32_equiv",
            "a64_arena_align_up_bic_equiv",
            "a64_subs_cmp_sub_bv64_equiv",
            "a64_subs_cmp_sub_bv32_equiv",
            "post_ra_copy_reorder_equiv",
            "k6_loop_mov_optimality_bracket",
        ],
    ),
    (
        "proofs/lean4/LeafMcRefinement.lean",
        "LeafMcRefinement",
        [
            "x64SignFill_append_eq_signExtend",
            "x64_udiv_zero_hi_reduces",
            "x64_udiv64_zero_hi_reduces",
            "x64_udiv32_zero_hi_reduces",
            "x64_sdiv_sext_hi_reduces",
            "x64_sdiv64_sext_hi_reduces",
            "x64_sdiv32_sext_hi_reduces",
            "x64_udiv64_nonzero_hi_counterexample",
            "x64_sdiv64_non_sext_hi_counterexample",
            "mc_cert_v2_replay_sound_and_fail_closed",
            "bv_sub_flags_ult_and_slt_exact",
            "bv_add_flags_carry_and_ovf_exact",
            "signExtend_preserves_eq_slt_and_ult",
            "rv64_sext32_preserves_all_cmp",
            "zeroExtend_preserves_eq_and_ult",
            "zeroExtend_does_not_preserve_slt_counterexample",
            "bv_x64_sub_and_add_flags_exact",
            "rv32_sext8_and_sext16_preserves_all_cmp",
            "arm32_bv32_ovf_and_cmp_flags_exact",
            "arm32_thumb_func_lsb_roundtrip_and_reject_even",
            "win64_sysv_abi_disjoint_and_callee_saved",
            "arm32_t32_bcond_and_b_offset_roundtrip",
            "le32_store_byte1_overwrite_reload_exact",
            "narrow_load_sext_vs_zext_disjoint",
            "mem_window_access_bounds_sound",
            "narrow_shift_norm_lshr_ashr_exact",
            "a64_x64_narrow_cmp_sext_and_sub_flags_exact",
            "loop_cutpoint_bisim_inductive",
            "loop_cutpoint_rotated_bisim_inductive",
            "loop_cutpoint_zero_trip_sound",
            "loop_downcounter_step_equiv",
            "loop_slt_step_exit_eq",
            "loop_cutpoint_negative_control_off_by_one",
            "mc_loop_cert_v2_replay_sound_and_fail_closed",
        ],
    ),
    (
        "proofs/lean4/KovaWasmMetatheory.lean",
        "KovaWasmMetatheory",
        [
            "wasm_label_depth_head",
            "wasm_label_depth_push_ne",
            "wasm_label_depth_getElem",
            "wasm_loop_vs_merge_label_distinct",
            "wasm_br0_merge_block_targets_head",
            "reachInDom_trans",
            "wasm_relooper_mout_no_edge_to_min",
            "wasm_relooper_mout_no_backedge_to_h",
            "wasm_relooper_topo_merge_order",
            "wasm_fwd_path_topo_lt",
            "wasm_reducible_fwd_acyclic",
            "wasm_irreducible_two_entry_loop_rejected",
            "wasm_fallback_br_table_dispatch_sound",
            "wasm_stack_parcopy_sound",
            "wasm_stack_parcopy_swap_cycle",
            "wasm_stack_parcopy_3cycle",
            "wasm_simd128_roundtrip_1byte",
            "wasm_simd128_roundtrip_2byte",
            "wasm_simd128_roundtrip_all_standard",
            "wasm_simd128_strict_ieee_no_relaxed_fma",
            "wasm_tailcall_gate_sound",
            "wasm_tailcall_opcodes_distinct",
        ],
    ),
]

STANDARD_AXIOMS_ONLY = {
    "propext",
    "Classical.choice",
    "Quot.sound",
}

# VF-10 / 02-kova P2-05: Strictly forbid `Lean.ofReduceBool` and `Lean.trustCompiler`
# across ALL Kova Lean 4 proofs (both exported Taut proofs and standalone Lean 4 files).
ALLOWED_AXIOMS = frozenset(STANDARD_AXIOMS_ONLY)
DISALLOWED_COMPILER_AXIOMS = frozenset({"Lean.ofReduceBool", "Lean.trustCompiler", "sorryAx"})

_NO_AXIOMS_RE = re.compile(r"^'([^']+)' does not depend on any axioms\s*$")
_HAS_AXIOMS_START_RE = re.compile(r"^'([^']+)' depends on axioms:\s*\[(.*)$")


def parse_and_audit_axiom_output(
    stdout: str,
    expected_full_names: list[str],
    allowed: set[str] | frozenset[str],
    context_label: str,
) -> int:
    """Strictly parse Lean 4 `#print axioms` output (including multi-line `[...]` lists)
    and assert exact 1:1 unique theorem-identity coverage with 0 disallowed axioms."""
    if len(expected_full_names) != len(set(expected_full_names)):
        dups = sorted({n for n in expected_full_names if expected_full_names.count(n) > 1})
        raise RuntimeError(f"{context_label}: duplicate theorem names in expected manifest: {dups[:5]}")
    expected_set = set(expected_full_names)
    seen: set[str] = set()

    lines = stdout.splitlines()
    i = 0
    while i < len(lines):
        raw_line = lines[i]
        line = raw_line.strip()
        i += 1
        if not line:
            continue
        m_none = _NO_AXIOMS_RE.match(line)
        if m_none:
            tname = m_none.group(1)
            if tname in seen:
                raise RuntimeError(f"{context_label}: duplicate #print axioms entry for '{tname}'")
            seen.add(tname)
            continue
        m_start = _HAS_AXIOMS_START_RE.match(line)
        if not m_start:
            raise RuntimeError(f"{context_label}: unexpected/malformed #print axioms line: {raw_line!r}")
        tname = m_start.group(1)
        rest = m_start.group(2)
        body_chunks = [rest]
        while "]" not in body_chunks[-1]:
            if i >= len(lines):
                raise RuntimeError(f"{context_label}: unclosed axiom list for theorem '{tname}'")
            body_chunks.append(lines[i])
            i += 1
        joined = "\n".join(body_chunks)
        close_idx = joined.find("]")
        trailing = joined[close_idx + 1 :].strip()
        if trailing:
            raise RuntimeError(
                f"{context_label}: unexpected trailing text after axiom list for '{tname}': {trailing!r}"
            )
        ax_body = joined[:close_idx]
        if tname in seen:
            raise RuntimeError(f"{context_label}: duplicate #print axioms entry for '{tname}'")
        seen.add(tname)
        axs = [a.strip() for a in ax_body.split(",") if a.strip()]
        if not axs:
            raise RuntimeError(f"{context_label}: empty axiom list for '{tname}'")
        bad = [a for a in axs if a not in allowed]
        if bad:
            raise RuntimeError(f"{context_label}: theorem '{tname}' uses disallowed axiom(s): {bad}")

    if seen != expected_set:
        missing = sorted(expected_set - seen)
        extra = sorted(seen - expected_set)
        raise RuntimeError(
            f"{context_label}: #print axioms theorem-set mismatch "
            f"(seen={len(seen)}, expected={len(expected_set)}, "
            f"missing={missing[:5]}, extra={extra[:5]})"
        )
    return len(seen)


def run_auditor_negative_controls() -> None:
    """Fail-closed self-test proving the axiom auditor catches compiler axioms,
    multi-line `sorryAx`, malformed output, and duplicate/missing theorem identities."""
    cases = [
        (
            "reject_trustCompiler",
            "'M.t1' depends on axioms: [propext, Lean.trustCompiler]\n",
            ["M.t1"],
        ),
        (
            "reject_ofReduceBool",
            "'M.t1' depends on axioms: [propext, Lean.ofReduceBool]\n",
            ["M.t1"],
        ),
        (
            "reject_multiline_sorryAx",
            "'M.t1' depends on axioms: [propext,\n  Classical.choice,\n  sorryAx]\n",
            ["M.t1"],
        ),
        (
            "reject_duplicate_hiding_missing",
            "'M.t1' does not depend on any axioms\n'M.t1' does not depend on any axioms\n",
            ["M.t1", "M.t2"],
        ),
        (
            "reject_unclosed_bracket",
            "'M.t1' depends on axioms: [propext, sorryAx\n",
            ["M.t1"],
        ),
    ]
    for label, sample_out, expected in cases:
        caught = False
        try:
            parse_and_audit_axiom_output(sample_out, expected, ALLOWED_AXIOMS, f"neg_ctrl:{label}")
        except RuntimeError:
            caught = True
        if not caught:
            raise RuntimeError(f"FAIL negative control `{label}`: auditor did NOT fail closed!")
    # Positive multi-line standard-axioms control MUST pass:
    n_ok = parse_and_audit_axiom_output(
        "'M.t1' depends on axioms: [propext,\n  Classical.choice,\n  Quot.sound]\n"
        "'M.t2' does not depend on any axioms\n",
        ["M.t1", "M.t2"],
        ALLOWED_AXIOMS,
        "pos_ctrl:multiline_std",
    )
    if n_ok != 2:
        raise RuntimeError(f"FAIL positive control: expected 2 checked theorems, got {n_ok}")


def audit_axioms(
    lean_bin: str,
    spec_path: str,
    out_dir: str,
    module_name: str,
    theorems: list[str],
    allowed_axioms: set[str] | frozenset[str] | None = None,
    lean_threads: int = 1,
) -> int:
    allowed = allowed_axioms if allowed_axioms is not None else ALLOWED_AXIOMS
    forbidden_in_allowed = DISALLOWED_COMPILER_AXIOMS.intersection(allowed)
    if forbidden_in_allowed:
        raise RuntimeError(f"disallowed compiler/sorry axioms present in allowlist: {sorted(forbidden_in_allowed)}")
    if len(theorems) != len(set(theorems)):
        dups = sorted({t for t in theorems if theorems.count(t) > 1})
        raise RuntimeError(f"duplicate theorem entries in manifest for {spec_path}: {dups[:5]}")
    src = open(spec_path, "r", encoding="utf-8").read()
    no_block_comments = re.sub(r"/-.*?-/", "", src, flags=re.S)
    code_only = "\n".join(re.sub(r"--.*$", "", line) for line in no_block_comments.splitlines())
    if re.search(r"\bsorry\b", code_only):
        raise RuntimeError(f"found `sorry` in code of {spec_path}")
    if re.search(r"\bnative_decide\b", code_only):
        raise RuntimeError(f"found `native_decide` in code of {spec_path}")
    check_path = os.path.join(out_dir, "audit.axioms.lean")
    with open(check_path, "w", encoding="utf-8") as f:
        f.write(src)
        f.write("\n")
        for thm in theorems:
            f.write(f"#print axioms {module_name}.{thm}\n")
    proc = subprocess.run(
        [lean_bin, "-j", str(max(1, lean_threads)), check_path],
        capture_output=True,
        text=True,
        timeout=360,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"lean axiom audit failed:\n{proc.stdout}\n{proc.stderr}")
    expected_full = [f"{module_name}.{thm}" for thm in theorems]
    return parse_and_audit_axiom_output(proc.stdout, expected_full, allowed, os.path.basename(spec_path))


def run_verify_proofs(taut: str, repo_root: str, mod_rel: str, tmp_dir: str) -> None:
    ver = subprocess.run(
        [taut, "verify-proofs", tmp_dir, "--solver", "lean4"],
        cwd=repo_root,
        capture_output=True,
        text=True,
        timeout=360,
    )
    if ver.returncode != 0:
        raise RuntimeError(f"FAIL verify-proofs {mod_rel}:\n{ver.stderr or ver.stdout}")


def run_audit_exported(
    lean: str,
    mod_rel: str,
    spec_path: str,
    ax_dir: str,
    module_name: str,
    theorems: list[str],
    lean_threads: int = 1,
) -> int:
    ax_checked = audit_axioms(lean, spec_path, ax_dir, module_name, theorems, lean_threads=lean_threads)
    if ax_checked != len(theorems):
        raise RuntimeError(f"FAIL {mod_rel}: axiom audit checked {ax_checked} != {len(theorems)} theorems")
    return ax_checked


def run_audit_standalone(
    lean: str,
    repo_root: str,
    lean_rel: str,
    mod_ns: str,
    thms: list[str],
    tmp_dir: str,
    lean_threads: int = 1,
) -> int:
    abs_lean = os.path.join(repo_root, lean_rel)
    ax_checked = audit_axioms(
        lean, abs_lean, tmp_dir, mod_ns, thms, STANDARD_AXIOMS_ONLY, lean_threads=lean_threads
    )
    if ax_checked != len(thms):
        raise RuntimeError(f"FAIL {lean_rel}: axiom audit checked {ax_checked} != {len(thms)} theorems")
    return ax_checked


def parse_shard_spec(spec: str) -> tuple[int, int]:
    """Parse `K/N` (1-indexed shard K out of N total shards)."""
    parts = spec.strip().split("/")
    if len(parts) != 2:
        raise ValueError(f"invalid --shard `{spec}` (expected K/N, e.g. 1/2)")
    k, n = int(parts[0]), int(parts[1])
    if n < 1 or k < 1 or k > n:
        raise ValueError(f"invalid --shard `{spec}` (must satisfy 1 <= K <= N)")
    return k, n


# Empirically calibrated LPT scheduling weights (proportional to export + Lean 4 check time).
# Keeps `MODULES` `min_expected` regression floors untouched while separating the three heaviest
# units (`rule_prover.taut`, `aarch64.taut`, `KovaMetatheory.lean`) onto distinct shards.
LPT_COST_WEIGHTS: dict[str, int] = {
    "verify/rule_prover.taut": 1560,
    "target/aarch64/aarch64.taut": 1285,
    "proofs/lean4/KovaMetatheory.lean": 1100,
    "target/riscv64/riscv64.taut": 565,
    "backend/obj/proofs/obj_proofs.taut": 395,
    "proofs/lean4/KovaOptimality.lean": 300,
    "opt/proofs/opt_proofs.taut": 285,
    "target/xtensa/xtensa.taut": 230,
    "opt/proofs/divconst_lean4.lean": 200,
    "target/arm32/arm32.taut": 195,
    "target/riscv32/riscv32.taut": 170,
    "proofs/lean4/LeafMcRefinement.lean": 220,
    "proofs/lean4/KovaWasmMetatheory.lean": 180,
    "backend/emit/a64/proofs/uxtw_proofs.taut": 135,
    "target/x86_64/x86_64.taut": 200,
    "target/x86_32/x86_32.taut": 170,
    "ir/abstract_proofs.taut": 85,
    "backend/runtime/proofs/rt_proofs.taut": 36,
    "mod_wasm/proofs/wasm_proofs.taut": 28,
}


def partition_lpt(
    modules: list[tuple[str, int]],
    standalone: list[tuple[str, str, list[str]]],
    shard_idx: int,
    shard_total: int,
) -> tuple[list[tuple[str, int]], list[tuple[str, str, list[str]]]]:
    """Deterministic LPT bin-packing across `shard_total` shards by calibrated verification cost.
    Guarantees every module and standalone Lean file is assigned to exactly one shard."""
    if shard_total == 1:
        return list(modules), list(standalone)
    weighted: list[tuple[int, str, int]] = []
    for i, (mod_rel, min_exp) in enumerate(modules):
        w = LPT_COST_WEIGHTS.get(mod_rel, max(1, min_exp))
        weighted.append((w, "mod", i))
    for i, (lean_rel, _, thms) in enumerate(standalone):
        w = LPT_COST_WEIGHTS.get(lean_rel, max(1, len(thms)))
        weighted.append((w, "raw", i))
    weighted.sort(key=lambda item: (-item[0], item[1], item[2]))
    loads = [0] * shard_total
    mod_buckets: list[list[int]] = [[] for _ in range(shard_total)]
    raw_buckets: list[list[int]] = [[] for _ in range(shard_total)]
    for weight, kind, idx in weighted:
        b = min(range(shard_total), key=lambda s: (loads[s], s))
        loads[b] += weight
        if kind == "mod":
            mod_buckets[b].append(idx)
        else:
            raw_buckets[b].append(idx)
    sel_mods = [modules[i] for i in sorted(mod_buckets[shard_idx - 1])]
    sel_raw = [standalone[i] for i in sorted(raw_buckets[shard_idx - 1])]
    return sel_mods, sel_raw


def main() -> int:
    ap = argparse.ArgumentParser(description="Independent Lean 4 Kernel Audit for Kova")
    ap.add_argument(
        "-j",
        "--jobs",
        type=int,
        default=min(4, max(1, os.cpu_count() or 2)),
        help="Parallel Lean 4 verification workers (default: min(4, cpu_count))",
    )
    ap.add_argument(
        "--shard",
        default="1/1",
        help="Deterministic LPT shard `K/N` (1-indexed, e.g. `1/2`, `2/2`; default: `1/1` = all)",
    )
    args = ap.parse_args()
    jobs = max(1, args.jobs)
    shard_idx, shard_total = parse_shard_spec(args.shard)
    lean_threads = max(1, (os.cpu_count() or 2) // jobs)

    run_auditor_negative_controls()
    print("  [Lean 4] auditor negative controls (trustCompiler/ofReduceBool/multiline sorryAx/dup/unclosed) -> PASS")

    taut = shutil.which("taut")
    lean = shutil.which("lean")
    if not taut:
        print("ERR: `taut` not found on PATH", file=sys.stderr)
        return 1
    if not lean:
        print("ERR: `lean` not found on PATH", file=sys.stderr)
        return 1

    sel_modules, sel_standalone = partition_lpt(MODULES, STANDALONE_LEAN_MODULES, shard_idx, shard_total)
    if shard_total > 1:
        print(
            f"  [Lean 4] shard {shard_idx}/{shard_total}: "
            f"{len(sel_modules)}/{len(MODULES)} Taut modules + "
            f"{len(sel_standalone)}/{len(STANDALONE_LEAN_MODULES)} standalone Lean files "
            f"(jobs={jobs}, lean_threads={lean_threads})"
        )

    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    total_theorems = 0
    total_axiom_checked = 0

    with tempfile.TemporaryDirectory(prefix="kova_lean4_suite_") as root_tmp:
        # Phase 1: Export selected Taut modules into isolated directories (sequential to avoid cache races)
        exported: list[tuple[int, str, str, str, str, list[str]]] = []
        for idx, (mod_rel, min_expected) in enumerate(sel_modules):
            mod_tmp = os.path.join(root_tmp, f"mod_{idx:02d}")
            ax_tmp = os.path.join(root_tmp, f"ax_{idx:02d}")
            os.makedirs(mod_tmp, exist_ok=True)
            os.makedirs(ax_tmp, exist_ok=True)
            exp = subprocess.run(
                [taut, "check", "--export-lean4", mod_tmp, mod_rel],
                cwd=repo_root,
                capture_output=True,
                text=True,
                timeout=360,
            )
            if exp.returncode != 0:
                print(f"FAIL export {mod_rel}:\n{exp.stderr or exp.stdout}", file=sys.stderr)
                return 2
            manifest_path = os.path.join(mod_tmp, "lean4_manifest.json")
            manifest = json.load(open(manifest_path, "r", encoding="utf-8"))
            theorems = [t["lean_theorem_name"] for t in manifest.get("obligations", [])]
            count = len(theorems)
            if count < min_expected:
                print(
                    f"FAIL {mod_rel}: expected >= {min_expected} Lean 4 theorems, got {count}",
                    file=sys.stderr,
                )
                return 2
            exported.append((idx, mod_rel, mod_tmp, ax_tmp, manifest["module_name"], theorems))

        # Phase 2: LPT-schedule `verify-proofs --solver lean4` + `#print axioms` in parallel
        # across completely separate directories so largest modules start at t=0.
        ver_futs: dict[int, object] = {}
        ax_futs: dict[int, object] = {}
        raw_futs: list[tuple[str, list[str], object]] = []

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for idx, mod_rel, mod_tmp, ax_tmp, module_name, theorems in sorted(
                exported, key=lambda item: len(item[5]), reverse=True
            ):
                spec_path = os.path.join(mod_tmp, "TautSpec.lean")
                ver_futs[idx] = pool.submit(run_verify_proofs, taut, repo_root, mod_rel, mod_tmp)
                ax_futs[idx] = pool.submit(
                    run_audit_exported, lean, mod_rel, spec_path, ax_tmp, module_name, theorems, lean_threads
                )
            for sidx, (lean_rel, mod_ns, thms) in enumerate(sel_standalone):
                raw_tmp = os.path.join(root_tmp, f"raw_{sidx:02d}")
                os.makedirs(raw_tmp, exist_ok=True)
                raw_futs.append(
                    (
                        lean_rel,
                        thms,
                        pool.submit(
                            run_audit_standalone, lean, repo_root, lean_rel, mod_ns, thms, raw_tmp, lean_threads
                        ),
                    )
                )

            # Collect results in deterministic module order
            for idx, mod_rel, _, _, _, theorems in exported:
                try:
                    ver_futs[idx].result()
                    ax_checked = ax_futs[idx].result()
                except Exception as exc:
                    print(str(exc), file=sys.stderr)
                    return 2
                count = len(theorems)
                total_theorems += count
                total_axiom_checked += ax_checked
                print(
                    f"  [Lean 4] {mod_rel:<32} -> PASS ({count}/{count} theorems, "
                    f"{ax_checked} #print axioms clean, 0 sorry)"
                )

            for lean_rel, thms, fut in raw_futs:
                try:
                    ax_checked = fut.result()
                except Exception as exc:
                    print(str(exc), file=sys.stderr)
                    return 2
                total_theorems += len(thms)
                total_axiom_checked += ax_checked
                print(
                    f"  [Lean 4] {lean_rel:<32} -> PASS ({len(thms)}/{len(thms)} theorems, "
                    f"{ax_checked} #print axioms clean [std-only], 0 sorry)"
                )

    shard_tag = f", shard={shard_idx}/{shard_total}" if shard_total > 1 else ""
    print(
        f"LEAN 4 KERNEL AUDIT PASS: {total_theorems}/{total_theorems} theorems verified "
        f"({total_axiom_checked} axiom checks clean, 0 sorry, 0 disallowed axioms, jobs={jobs}{shard_tag})!"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
