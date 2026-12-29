/-
  proofs/lean4/KovaWave3VerifyLinkProofs.lean — Kova Tier-1 Proof Coverage Wave 3B Metatheory

  Zero incomplete proofs, zero custom axioms, zero native_decide/bv_decide; standard Lean 4.36.0 axioms ONLY
  (`propext`, `Classical.choice`, `Quot.sound`).

  Chapters:
    1. Certificate Verifier & Proof-Receipt Soundness (`verify/`, `verify/cert/`):
       - `mc_cert_v2_classify_verdict` 8-boolean lattice, monotonicity, & single-bit negative controls
       - `LeafBvBuilder` boolean/majority/carry/NZCV flag algebra & balanced OR-tree reduction
       - `x64_bv_is_forbidden_reg_saved`, `x64_save_slot_overlaps`, `mem_window_access_valid`
       - `rule_ingest_cert_valid`, `aegraph_eclass_merge_allowed`, `compile_time_verify_gate`
       - `watchdog_classify_z3_outcome`, `watchdog_classify_verdict`, `wd_clamp_*`, `mc_receipt_*`
    2. Backend IR/MIR/MC Verification Invariants (`backend/verify/`):
       - `stack_wcsu` (`wcsu_step_call`, `wcsu_step_tail`, `effective_frame_limit`, `stack_scc_is_growing`, `stack_budget_violated`)
       - `loop_witness` (`D-81` `certify_loop_mov_bracket` trichotomy & AArch64 word classifier disjointness)
       - `opt_tv` (`opt_tv_refinement_step_ok` preorder, trap equivalence, poison monotonicity & negative controls)
       - `par_verify` & `leaf_mc_dag` (schedule-independent earliest-error selection & topological ordering)
    3. Linker Relocation, Section Layout, Address-Significance & Pipeline Safety (`backend/link/`, `backend/pipeline/`):
       - `link_verify` (`VF-13` P0-13 ARM64 PE `ADRP`/`PAGE21`, `PAGEOFF12`, `B`/`BL` `imm26`, P0-14 data relocs, P1-10 BSS align)
       - `exe_common` Page4K/Page16K alignment & slack bounds
       - `direct_exe` mode dispatch & ICF entry preservation
       - `lazy_lib` KIR generic dedup 5-premise safety lattice & negative controls
       - `cabi_merge` `PATTR_CABI_MASK` attribute bitfield remap roundtrip
       - `fn_byte_cache` verification verdict & `driver` target-ID / error-code disjointness
    4. TCK Cross-Arch Conformance & `libkova` C-ABI Boundary Safety (`tck/`, `libkova/`):
       - `tck` two's-complement `u32`/`s32`/`s16`/`s8` bijections, sign extension, `x64sim_u64_lt` XOR-sign order
       - `x64sim_eval_cc` / `x86sim_eval_cc` condition-code complementarity & `x86sim_pack4x32`/`lane32` bijection
       - Simulator guest RAM access non-overflow bounds (`rvsim`, `xtsim`, `x64sim`, `x86sim`)
       - `libkova` 4-slot C-ABI output-pointer aliasing guard soundness, `KJIT` v1 metadata layout, & direct-exe flags
-/

namespace KovaWave3VerifyLinkProofs

-- =========================================================================
-- Shared Bitvector Helpers
-- =========================================================================

private theorem bv32_bit_false_of_lt {x : BitVec 32} {k i : Nat}
    (hx : x.toNat < 2 ^ k) (hi : i < 32) (hki : k ≤ i) : x[i] = false := by
  rw [BitVec.getElem_eq_testBit_toNat]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hki))

private theorem nat_lt2_all {P : Nat → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, i < 2 → P i := by
  intro i hi; match i with | 0 => exact h0 | 1 => exact h1 | _ + 2 => omega

private theorem nat_lt3_all {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i, i < 3 → P i := by
  intro i hi; match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | _ + 3 => omega

private theorem nat_lt4_all {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, i < 4 → P i := by
  intro i hi
  match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | _ + 4 => omega

private theorem nat_lt5_all {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ i, i < 5 → P i := by
  intro i hi
  match i with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
  | _ + 5 => omega

private theorem nat_lt6_all {P : Nat → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ i, i < 6 → P i := by
  intro i hi
  match i with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4 | 5 => exact h5
  | _ + 6 => omega

private theorem nat_lt8_all {P : Nat → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) :
    ∀ i, i < 8 → P i := by
  intro i hi
  match i with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | _ + 8 => omega

private theorem nat_lt16_all {P : Nat → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) :
    ∀ i, i < 16 → P i := by
  intro i hi
  match i with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | 8 => exact h8 | 9 => exact h9 | 10 => exact h10 | 11 => exact h11
  | 12 => exact h12 | 13 => exact h13 | 14 => exact h14 | 15 => exact h15
  | _ + 16 => omega

private theorem nat_lt32_all {P : Nat → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15)
    (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19) (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23)
    (h24 : P 24) (h25 : P 25) (h26 : P 26) (h27 : P 27) (h28 : P 28) (h29 : P 29) (h30 : P 30) (h31 : P 31) :
    ∀ i, i < 32 → P i := by
  intro i hi
  match i with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | 8 => exact h8 | 9 => exact h9 | 10 => exact h10 | 11 => exact h11
  | 12 => exact h12 | 13 => exact h13 | 14 => exact h14 | 15 => exact h15
  | 16 => exact h16 | 17 => exact h17 | 18 => exact h18 | 19 => exact h19
  | 20 => exact h20 | 21 => exact h21 | 22 => exact h22 | 23 => exact h23
  | 24 => exact h24 | 25 => exact h25 | 26 => exact h26 | 27 => exact h27
  | 28 => exact h28 | 29 => exact h29 | 30 => exact h30 | 31 => exact h31
  | _ + 32 => omega

private theorem bv32_ext_all {x y : BitVec 32} (h : ∀ i, i < 32 → x.getLsbD i = y.getLsbD i) :
    x = y := by
  ext i hi; rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]; exact h i hi

private theorem bv_and_pow2_sub1_toNat {w : Nat} (x : BitVec w) (k : Nat) (hk : k ≤ w) :
    (x &&& BitVec.ofNat w (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  have h1 : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hk
  have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]

-- =========================================================================
-- Chapter 1: Certificate Verifier & Proof-Receipt Soundness (`verify/`, `verify/cert/`)
-- =========================================================================

inductive McVerdict where
  | refinedMachineCode
  | refuted
  | unsupported
  deriving DecidableEq, Repr

/-- Model of `verify/cert/mc_cert_v2.taut::mc_cert_v2_classify_verdict`. -/
def mcCertV2Classify (schemaV2 sealOk objShaOk codeShaOk kirShaOk decOk satOk unsatOk : Bool) : McVerdict :=
  if schemaV2 && sealOk && objShaOk && codeShaOk && kirShaOk && decOk && satOk && unsatOk then
    .refinedMachineCode
  else
    .unsupported

theorem certv2_classify_all_true_refined :
    mcCertV2Classify true true true true true true true true = .refinedMachineCode := rfl

theorem certv2_classify_iff_all_true (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) :
    mcCertV2Classify b1 b2 b3 b4 b5 b6 b7 b8 = .refinedMachineCode ↔
      (b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = true ∧ b7 = true ∧ b8 = true) := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> cases b8 <;> decide

theorem certv2_classify_never_refuted (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) :
    mcCertV2Classify b1 b2 b3 b4 b5 b6 b7 b8 ≠ .refuted := by
  unfold mcCertV2Classify
  split <;> intro h <;> cases h

theorem certv2_neg_schema_false (b2 b3 b4 b5 b6 b7 b8 : Bool) :
    mcCertV2Classify false b2 b3 b4 b5 b6 b7 b8 = .unsupported := by
  simp [mcCertV2Classify]

theorem certv2_neg_seal_false (b1 b3 b4 b5 b6 b7 b8 : Bool) :
    mcCertV2Classify b1 false b3 b4 b5 b6 b7 b8 = .unsupported := by
  cases b1 <;> simp [mcCertV2Classify]

theorem certv2_neg_obj_sha_false (b1 b2 b4 b5 b6 b7 b8 : Bool) :
    mcCertV2Classify b1 b2 false b4 b5 b6 b7 b8 = .unsupported := by
  cases b1 <;> cases b2 <;> simp [mcCertV2Classify]

theorem certv2_neg_code_sha_false (b1 b2 b3 b5 b6 b7 b8 : Bool) :
    mcCertV2Classify b1 b2 b3 false b5 b6 b7 b8 = .unsupported := by
  cases b1 <;> cases b2 <;> cases b3 <;> simp [mcCertV2Classify]

theorem certv2_neg_kir_sha_false (b1 b2 b3 b4 b6 b7 b8 : Bool) :
    mcCertV2Classify b1 b2 b3 b4 false b6 b7 b8 = .unsupported := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp [mcCertV2Classify]

theorem certv2_neg_decoded_false (b1 b2 b3 b4 b5 b7 b8 : Bool) :
    mcCertV2Classify b1 b2 b3 b4 b5 false b7 b8 = .unsupported := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> simp [mcCertV2Classify]

theorem certv2_neg_sat_false (b1 b2 b3 b4 b5 b6 b8 : Bool) :
    mcCertV2Classify b1 b2 b3 b4 b5 b6 false b8 = .unsupported := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> simp [mcCertV2Classify]

theorem certv2_neg_unsat_false (b1 b2 b3 b4 b5 b6 b7 : Bool) :
    mcCertV2Classify b1 b2 b3 b4 b5 b6 b7 false = .unsupported := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> simp [mcCertV2Classify]

theorem certv2_classify_monotone (a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8 : Bool)
    (h1 : a1 = true → b1 = true) (h2 : a2 = true → b2 = true)
    (h3 : a3 = true → b3 = true) (h4 : a4 = true → b4 = true)
    (h5 : a5 = true → b5 = true) (h6 : a6 = true → b6 = true)
    (h7 : a7 = true → b7 = true) (h8 : a8 = true → b8 = true)
    (ha : mcCertV2Classify a1 a2 a3 a4 a5 a6 a7 a8 = .refinedMachineCode) :
    mcCertV2Classify b1 b2 b3 b4 b5 b6 b7 b8 = .refinedMachineCode := by
  rw [certv2_classify_iff_all_true] at ha ⊢
  exact ⟨h1 ha.1, h2 ha.2.1, h3 ha.2.2.1, h4 ha.2.2.2.1,
         h5 ha.2.2.2.2.1, h6 ha.2.2.2.2.2.1, h7 ha.2.2.2.2.2.2.1, h8 ha.2.2.2.2.2.2.2⟩

/-- Model of 3-segment inductive loop replay conjunction (`verify/cert/mc_loop_cert_v2.taut`). -/
def loopCert3SegOk (cutOk s1Sat s1Unsat s2Sat s2Unsat s3Sat s3Unsat : Bool) : Bool :=
  cutOk && s1Sat && s1Unsat && s2Sat && s2Unsat && s3Sat && s3Unsat

theorem loop_cert_3seg_iff_all (c a1 b1 a2 b2 a3 b3 : Bool) :
    loopCert3SegOk c a1 b1 a2 b2 a3 b3 = true ↔
      (c = true ∧ a1 = true ∧ b1 = true ∧ a2 = true ∧ b2 = true ∧ a3 = true ∧ b3 = true) := by
  cases c <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;> decide

theorem loop_cert_3seg_neg_cutpoint (a1 b1 a2 b2 a3 b3 : Bool) :
    loopCert3SegOk false a1 b1 a2 b2 a3 b3 = false := by
  simp [loopCert3SegOk]

theorem loop_cert_3seg_neg_seg1_unsat (c a1 a2 b2 a3 b3 : Bool) :
    loopCert3SegOk c a1 false a2 b2 a3 b3 = false := by
  cases c <;> cases a1 <;> simp [loopCert3SegOk]

theorem loop_cert_3seg_neg_seg2_unsat (c a1 b1 a2 a3 b3 : Bool) :
    loopCert3SegOk c a1 b1 a2 false a3 b3 = false := by
  cases c <;> cases a1 <;> cases b1 <;> cases a2 <;> simp [loopCert3SegOk]

theorem loop_cert_3seg_neg_seg3_unsat (c a1 b1 a2 b2 a3 : Bool) :
    loopCert3SegOk c a1 b1 a2 b2 a3 false = false := by
  cases c <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> simp [loopCert3SegOk]

/-- Model of `verify/leaf_mc_refine.taut::endpoint_for` & `endpoint_monotone_ok`. -/
inductive McEndpoint where
  | machineCode
  | kir
  | unverified
  deriving DecidableEq, Repr

def endpointRank : McEndpoint → Nat
  | .unverified => 0
  | .kir => 1
  | .machineCode => 2

def endpointMonotoneOk (claimed proved : McEndpoint) : Bool :=
  decide (endpointRank claimed ≤ endpointRank proved)

theorem endpoint_monotone_refl (e : McEndpoint) :
    endpointMonotoneOk e e = true := by
  cases e <;> decide

theorem endpoint_monotone_trans (a b c : McEndpoint)
    (hab : endpointMonotoneOk a b = true) (hbc : endpointMonotoneOk b c = true) :
    endpointMonotoneOk a c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [endpointMonotoneOk, endpointRank]

theorem endpoint_monotone_antisymm (a b : McEndpoint)
    (hab : endpointMonotoneOk a b = true) (hba : endpointMonotoneOk b a = true) :
    a = b := by
  cases a <;> cases b <;> simp_all [endpointMonotoneOk, endpointRank]

theorem endpoint_neg_unverified_cannot_claim_mc :
    endpointMonotoneOk .machineCode .unverified = false := rfl

theorem endpoint_neg_kir_cannot_claim_mc :
    endpointMonotoneOk .machineCode .kir = false := rfl

/-- Model of `verify/cert/bv_builder.taut::b_maj` and 1-bit boolean algebra. -/
def bMaj (a b c : Bool) : Bool := (a && b) || ((a || b) && c)

theorem bmaj_comm_ab (a b c : Bool) : bMaj a b c = bMaj b a c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bmaj_comm_bc (a b c : Bool) : bMaj a b c = bMaj a c b := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bmaj_comm_ac (a b c : Bool) : bMaj a b c = bMaj c b a := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bmaj_self_duality (a b c : Bool) : bMaj (!a) (!b) (!c) = !bMaj a b c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bmaj_diag_ab (a c : Bool) : bMaj a a c = a := by
  cases a <;> cases c <;> rfl

theorem bmaj_diag_ac (a b : Bool) : bMaj a b a = a := by
  cases a <;> cases b <;> rfl

theorem bmaj_diag_bc (a b : Bool) : bMaj a b b = b := by
  cases a <;> cases b <;> rfl

theorem bmaj_zero_is_and (a b : Bool) : bMaj a b false = (a && b) := by
  cases a <;> cases b <;> rfl

theorem bmaj_one_is_or (a b : Bool) : bMaj a b true = (a || b) := by
  cases a <;> cases b <;> rfl

theorem bmaj_full_adder_carry_equiv (a b cin : Bool) :
    bMaj a b cin = decide ((a.toNat + b.toNat + cin.toNat) ≥ 2) := by
  cases a <;> cases b <;> cases cin <;> rfl

/-- Model of `verify/cert/bv_builder.taut::b_ite` and `bv_ite`. -/
def bIte (c t e : Bool) : Bool := (c && t) || (!c && e)

theorem bite_true (t e : Bool) : bIte true t e = t := by cases t <;> cases e <;> rfl
theorem bite_false (t e : Bool) : bIte false t e = e := by cases t <;> cases e <;> rfl
theorem bite_same (c x : Bool) : bIte c x x = x := by cases c <;> cases x <;> rfl
theorem bite_ident (c : Bool) : bIte c true false = c := by cases c <;> rfl
theorem bite_not (c : Bool) : bIte c false true = !c := by cases c <;> rfl
theorem bite_neg_cond (c t e : Bool) : bIte (!c) t e = bIte c e t := by
  cases c <;> cases t <;> cases e <;> rfl

theorem bv_ite_mask_sound {w : Nat} (c : Bool) (t e : BitVec w) :
    (let m : BitVec w := if c then BitVec.allOnes w else 0#w
     (m &&& t) ||| ((~~~m) &&& e)) = if c then t else e := by
  cases c <;> simp

/-- Model of `verify/cert/bv_builder.taut::bv_is_nonzero` balanced OR-tree split invariance. -/
theorem bv_or_zero_iff {w : Nat} (x y : BitVec w) :
    (x ||| y = 0#w) ↔ (x = 0#w ∧ y = 0#w) := by
  constructor
  · intro h
    constructor
    · ext i hi
      have hi0 := congrArg (·[i]) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero] at hi0 ⊢
      cases hx : x[i] <;> simp_all
    · ext i hi
      have hi0 := congrArg (·[i]) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero] at hi0 ⊢
      cases hy : y[i] <;> simp_all
  · rintro ⟨hx, hy⟩
    subst hx; subst hy; simp

theorem bv_xor_zero_iff_eq {w : Nat} (x y : BitVec w) :
    (x ^^^ y = 0#w) ↔ x = y := by
  constructor
  · intro h
    ext i hi
    have hi0 := congrArg (·[i]) h
    simp only [BitVec.getElem_xor, BitVec.getElem_zero] at hi0
    cases hx : x[i] <;> cases hy : y[i] <;> simp_all
  · intro h; subst h; simp

theorem bv_zext_nonzero_iff {w1 w2 : Nat} (x : BitVec w1) (hle : w1 ≤ w2) :
    (x.zeroExtend w2 ≠ 0#w2) ↔ (x ≠ 0#w1) := by
  constructor
  · intro hne hx
    apply hne
    subst hx
    simp [BitVec.zeroExtend]
  · intro hx hz
    apply hx
    have ht : (x.zeroExtend w2).toNat = (0#w2).toNat := congrArg BitVec.toNat hz
    rw [BitVec.toNat_setWidth, BitVec.toNat_zero] at ht
    have hlt : x.toNat < 2 ^ w2 := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hle)
    rw [Nat.mod_eq_of_lt hlt] at ht
    exact BitVec.eq_of_toNat_eq ht

/-- Model of `verify/cert/bv_x64_abi.taut::x64_bv_is_forbidden_reg` & `x64_bv_is_forbidden_reg_saved`. -/
def x64BvIsForbiddenReg (r : Nat) (isWin64 : Bool) : Bool :=
  if 3 ≤ r && r ≤ 5 then true
  else if isWin64 then (6 ≤ r && r ≤ 7) || (12 ≤ r && r ≤ 15)
  else (12 ≤ r && r ≤ 15)

def x64BvIsForbiddenRegSaved (r : Nat) (isWin64 : Bool) (savedMask : Nat) : Bool :=
  if r == 4 || r == 5 then true
  else if !x64BvIsForbiddenReg r isWin64 then false
  else if r < 16 && (((savedMask >>> r) &&& 1) != 0) then false
  else true

theorem x64_abi_rsp_always_forbidden (isWin64 : Bool) (mask : Nat) :
    x64BvIsForbiddenRegSaved 4 isWin64 mask = true := by
  simp [x64BvIsForbiddenRegSaved]

theorem x64_abi_rbp_always_forbidden (isWin64 : Bool) (mask : Nat) :
    x64BvIsForbiddenRegSaved 5 isWin64 mask = true := by
  simp [x64BvIsForbiddenRegSaved]

theorem x64_abi_sysv_caller_regs_allowed (mask : Nat) :
    x64BvIsForbiddenRegSaved 0 false mask = false ∧
    x64BvIsForbiddenRegSaved 1 false mask = false ∧
    x64BvIsForbiddenRegSaved 2 false mask = false ∧
    x64BvIsForbiddenRegSaved 6 false mask = false ∧
    x64BvIsForbiddenRegSaved 7 false mask = false ∧
    x64BvIsForbiddenRegSaved 8 false mask = false ∧
    x64BvIsForbiddenRegSaved 9 false mask = false ∧
    x64BvIsForbiddenRegSaved 10 false mask = false ∧
    x64BvIsForbiddenRegSaved 11 false mask = false := by
  simp [x64BvIsForbiddenRegSaved, x64BvIsForbiddenReg]

theorem x64_abi_win64_rsi_rdi_forbidden_unsaved :
    x64BvIsForbiddenRegSaved 6 true 0 = true ∧
    x64BvIsForbiddenRegSaved 7 true 0 = true := by
  decide

theorem x64_abi_win64_rsi_rdi_allowed_when_saved :
    x64BvIsForbiddenRegSaved 6 true (1 <<< 6) = false ∧
    x64BvIsForbiddenRegSaved 7 true (1 <<< 7) = false := by
  decide

theorem x64_abi_rbx_saved_allowed (isWin64 : Bool) :
    x64BvIsForbiddenRegSaved 3 isWin64 (1 <<< 3) = false := by
  cases isWin64 <;> decide

theorem x64_abi_rbx_unsaved_forbidden (isWin64 : Bool) :
    x64BvIsForbiddenRegSaved 3 isWin64 0 = true := by
  cases isWin64 <;> decide

theorem x64_abi_zero_mask_matches_base_for_valid (r : Nat) (isWin64 : Bool) :
    x64BvIsForbiddenRegSaved r isWin64 0 = x64BvIsForbiddenReg r isWin64 := by
  unfold x64BvIsForbiddenRegSaved x64BvIsForbiddenReg
  have hz : ∀ k : Nat, (((0 >>> k) &&& 1) != 0) = false := by intro k; simp
  simp only [hz, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  cases isWin64 <;>
    by_cases h4 : r = 4 <;> by_cases h5 : r = 5 <;>
    by_cases h3 : 3 ≤ r <;> by_cases h5le : r ≤ 5 <;>
    by_cases h6 : 6 ≤ r <;> by_cases h7 : r ≤ 7 <;>
    by_cases h12 : 12 ≤ r <;> by_cases h15 : r ≤ 15 <;>
    simp_all <;> omega

/-- Model of `verify/cert/bv_x64_abi.taut::x64_bv_check_no_save_slot_overlap` & `verify/cert/bv_mem.taut::mem_window_access_valid`. -/
def intervalOverlaps (a lenA b lenB : Int) : Bool :=
  decide (a < b + lenB ∧ b < a + lenA)

theorem interval_overlaps_symm (a la b lb : Int) :
    intervalOverlaps a la b lb = intervalOverlaps b lb a la := by
  unfold intervalOverlaps
  by_cases h : a < b + lb ∧ b < a + la
  · simp [h]
  · simp only [h, decide_false]
    have h' : ¬(b < a + la ∧ a < b + lb) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
    simp [h']

theorem interval_overlaps_self_pos (a len : Int) (h : 0 < len) :
    intervalOverlaps a len a len = true := by
  unfold intervalOverlaps; simp; omega

theorem interval_overlaps_zero_len_false (a b lb : Int) (_hlb : 0 ≤ lb) :
    intervalOverlaps a 0 b lb = false ∨ (b < a ∧ a < b + lb) := by
  unfold intervalOverlaps
  by_cases h : b < a ∧ a < b + lb
  · right; exact h
  · left; simp; omega

theorem interval_disjoint_adjacent_right (a la lb : Int) :
    intervalOverlaps a la (a + la) lb = false := by
  unfold intervalOverlaps; simp

theorem interval_disjoint_adjacent_left (a la lb : Int) :
    intervalOverlaps (a - lb) lb a la = false := by
  unfold intervalOverlaps; simp

theorem interval_overlap_monotone_len (a la1 la2 b lb : Int) (hle : la1 ≤ la2)
    (h : intervalOverlaps a la1 b lb = true) :
    intervalOverlaps a la2 b lb = true := by
  unfold intervalOverlaps at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  omega

def memWindowAccessValid (off nbytes window : Int) : Bool :=
  decide (0 ≤ off ∧ 0 < nbytes ∧ nbytes ≤ 8 ∧ off + nbytes ≤ window)

theorem mem_window_valid_implies_in_bounds (off nb win : Int)
    (h : memWindowAccessValid off nb win = true) :
    0 ≤ off ∧ off + nb ≤ win ∧ 0 < win := by
  unfold memWindowAccessValid at h
  simp only [decide_eq_true_eq] at h
  omega

theorem mem_window_neg_negative_off (off nb win : Int) (h : off < 0) :
    memWindowAccessValid off nb win = false := by
  unfold memWindowAccessValid; simp; omega

theorem mem_window_neg_zero_bytes (off win : Int) :
    memWindowAccessValid off 0 win = false := by
  unfold memWindowAccessValid; simp

theorem mem_window_neg_exceeds_8 (off nb win : Int) (h : nb > 8) :
    memWindowAccessValid off nb win = false := by
  unfold memWindowAccessValid; simp; omega

theorem mem_window_neg_past_end (off nb win : Int) (h : off + nb > win) :
    memWindowAccessValid off nb win = false := by
  unfold memWindowAccessValid; simp; omega

theorem mem_window_monotone_window (off nb w1 w2 : Int) (hle : w1 ≤ w2)
    (h : memWindowAccessValid off nb w1 = true) :
    memWindowAccessValid off nb w2 = true := by
  unfold memWindowAccessValid at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  omega

/-- Model of `verify/rule_ingest_cert.taut` ingestion gate & AEGraph flag discipline. -/
def ruleIngestCertValid (bw solverTag : Nat) (isSmoke digestOk anchorOk : Bool) : Bool :=
  (bw == 32 || bw == 64 || bw == 128) && (solverTag ≤ 2) && !isSmoke && digestOk && anchorOk

theorem rule_ingest_rejects_4bit (st : Nat) (s d a : Bool) :
    ruleIngestCertValid 4 st s d a = false := by
  simp [ruleIngestCertValid]

theorem rule_ingest_rejects_16bit (st : Nat) (s d a : Bool) :
    ruleIngestCertValid 16 st s d a = false := by
  simp [ruleIngestCertValid]

theorem rule_ingest_rejects_smoke_solver (bw : Nat) (s d a : Bool) :
    ruleIngestCertValid bw 3 s d a = false := by
  simp [ruleIngestCertValid]

theorem rule_ingest_rejects_smoke_flag (bw st : Nat) (d a : Bool) :
    ruleIngestCertValid bw st true d a = false := by
  simp [ruleIngestCertValid]

theorem rule_ingest_rejects_bad_digest (bw st : Nat) (s a : Bool) :
    ruleIngestCertValid bw st s false a = false := by
  simp [ruleIngestCertValid]

theorem rule_ingest_rejects_empty_anchor (bw st : Nat) (s d : Bool) :
    ruleIngestCertValid bw st s d false = false := by
  simp [ruleIngestCertValid]

theorem rule_ingest_accepts_valid_32_64_128 :
    ruleIngestCertValid 32 0 false true true = true ∧
    ruleIngestCertValid 64 1 false true true = true ∧
    ruleIngestCertValid 128 2 false true true = true := by
  decide

def aegraphMergeAllowed (semTag : Nat) (lhsFlags rhsFlags mask : BitVec 32) : Bool :=
  (semTag == 0) && ((lhsFlags &&& mask) == (rhsFlags &&& mask))

theorem aegraph_merge_refl (f m : BitVec 32) :
    aegraphMergeAllowed 0 f f m = true := by
  simp [aegraphMergeAllowed]

theorem aegraph_merge_symm (s : Nat) (f1 f2 m : BitVec 32) :
    aegraphMergeAllowed s f1 f2 m = aegraphMergeAllowed s f2 f1 m := by
  unfold aegraphMergeAllowed
  by_cases h : (f1 &&& m) = (f2 &&& m)
  · simp [h]
  · have h' : (f2 &&& m) ≠ (f1 &&& m) := fun eq => h eq.symm
    have b1 : ((f1 &&& m) == (f2 &&& m)) = false := beq_eq_false_iff_ne.mpr h
    have b2 : ((f2 &&& m) == (f1 &&& m)) = false := beq_eq_false_iff_ne.mpr h'
    simp [b1, b2]

theorem aegraph_merge_trans (f1 f2 f3 m : BitVec 32)
    (h12 : aegraphMergeAllowed 0 f1 f2 m = true)
    (h23 : aegraphMergeAllowed 0 f2 f3 m = true) :
    aegraphMergeAllowed 0 f1 f3 m = true := by
  simp only [aegraphMergeAllowed, beq_iff_eq, beq_self_eq_true, Bool.true_and] at h12 h23 ⊢
  exact h12.trans h23

theorem aegraph_merge_neg_oneway (f1 f2 m : BitVec 32) :
    aegraphMergeAllowed 1 f1 f2 m = false := by
  simp [aegraphMergeAllowed]

theorem aegraph_merge_neg_approx (f1 f2 m : BitVec 32) :
    aegraphMergeAllowed 2 f1 f2 m = false := by
  simp [aegraphMergeAllowed]

theorem aegraph_merge_neg_flag_mismatch (f1 f2 m : BitVec 32)
    (hne : (f1 &&& m) ≠ (f2 &&& m)) :
    aegraphMergeAllowed 0 f1 f2 m = false := by
  simp [aegraphMergeAllowed, hne]

def compileVerifyGate (c p b d n : Bool) : Bool := c && p && b && d && n

theorem compile_gate_iff_all (c p b d n : Bool) :
    compileVerifyGate c p b d n = true ↔ (c = true ∧ p = true ∧ b = true ∧ d = true ∧ n = true) := by
  cases c <;> cases p <;> cases b <;> cases d <;> cases n <;> decide

theorem compile_gate_neg_cert (p b d n : Bool) : compileVerifyGate false p b d n = false := by
  simp [compileVerifyGate]
theorem compile_gate_neg_premise (c b d n : Bool) : compileVerifyGate c false b d n = false := by
  cases c <;> simp [compileVerifyGate]
theorem compile_gate_neg_code_bind (c p d n : Bool) : compileVerifyGate c p false d n = false := by
  cases c <;> cases p <;> simp [compileVerifyGate]
theorem compile_gate_neg_decode (c p b n : Bool) : compileVerifyGate c p b false n = false := by
  cases c <;> cases p <;> cases b <;> simp [compileVerifyGate]
theorem compile_gate_neg_nonvac (c p b d : Bool) : compileVerifyGate c p b d false = false := by
  cases c <;> cases p <;> cases b <;> cases d <;> simp [compileVerifyGate]

/-- Model of `verify/verify_watchdog.taut::wd_clamp_nonneg`, `wd_clamp_bound`, `watchdog_classify_*`. -/
def wdClampNonneg (v : Int) : Int := if v < 0 then 0 else v
def wdClampBound (v hi : Int) : Int := if v < 0 then 0 else if v > hi then hi else v

theorem wd_clamp_nonneg_ge_zero (v : Int) : 0 ≤ wdClampNonneg v := by
  unfold wdClampNonneg; split <;> omega

theorem wd_clamp_nonneg_idempotent (v : Int) : wdClampNonneg (wdClampNonneg v) = wdClampNonneg v := by
  unfold wdClampNonneg; split <;> (try split) <;> omega

theorem wd_clamp_nonneg_monotone (a b : Int) (h : a ≤ b) : wdClampNonneg a ≤ wdClampNonneg b := by
  unfold wdClampNonneg; split <;> split <;> omega

theorem wd_clamp_bound_in_range (v hi : Int) (hhi : 0 ≤ hi) :
    0 ≤ wdClampBound v hi ∧ wdClampBound v hi ≤ hi := by
  unfold wdClampBound; split <;> (try split) <;> omega

theorem wd_clamp_bound_idempotent (v hi : Int) (hhi : 0 ≤ hi) :
    wdClampBound (wdClampBound v hi) hi = wdClampBound v hi := by
  unfold wdClampBound; split <;> (try split) <;> (try split) <;> omega

theorem wd_clamp_bound_monotone (a b hi : Int) (h : a ≤ b) (hhi : 0 ≤ hi) :
    wdClampBound a hi ≤ wdClampBound b hi := by
  unfold wdClampBound; split <;> (try split) <;> (try split) <;> omega

inductive WdOutcome where
  | verifiedUnsat | refutedSat | timedOut | rlimitExceeded | solverUnknown | solverError
  deriving DecidableEq, Repr

def wdClassifyZ3 (exitCode : Int) (wallTo isUnsat isSat hasRl hasTo isUnk : Bool) : WdOutcome :=
  if wallTo then .timedOut
  else if exitCode ≠ 0 then
    if hasRl then .rlimitExceeded else if hasTo then .timedOut else .solverError
  else if isUnsat && !isSat then .verifiedUnsat
  else if isSat && !isUnsat then .refutedSat
  else if hasRl then .rlimitExceeded
  else if hasTo then .timedOut
  else if isUnk then .solverUnknown
  else .solverError

theorem wd_z3_wall_timeout_always_timedout (ec : Int) (u s r t k : Bool) :
    wdClassifyZ3 ec true u s r t k = .timedOut := by
  simp [wdClassifyZ3]

theorem wd_z3_nonzero_exit_never_verified (ec : Int) (hec : ec ≠ 0) (w u s r t k : Bool) :
    wdClassifyZ3 ec w u s r t k ≠ .verifiedUnsat := by
  unfold wdClassifyZ3
  cases w
  · simp only [Bool.false_eq_true, ↓reduceIte, hec, ne_eq, not_false_eq_true]
    cases r <;> cases t <;> decide
  · simp

theorem wd_z3_ambiguous_sat_unsat_fails_closed (r t k : Bool) :
    wdClassifyZ3 0 false true true r t k ≠ .verifiedUnsat ∧
    wdClassifyZ3 0 false true true r t k ≠ .refutedSat := by
  unfold wdClassifyZ3
  cases r <;> cases t <;> cases k <;> decide

theorem wd_z3_verified_iff (ec : Int) (w u s r t k : Bool) :
    wdClassifyZ3 ec w u s r t k = .verifiedUnsat ↔ (w = false ∧ ec = 0 ∧ u = true ∧ s = false) := by
  unfold wdClassifyZ3
  by_cases hw : w = true
  · simp [hw]
  · have hwf : w = false := Bool.eq_false_iff.mpr hw
    subst hwf
    by_cases hec : ec = 0
    · subst hec
      cases u <;> cases s <;> cases r <;> cases t <;> cases k <;> decide
    · simp only [Bool.false_eq_true, ↓reduceIte, hec, ne_eq, not_false_eq_true]
      cases r <;> cases t <;> simp

inductive WdVerdict where
  | clean | slowWarning | hardTimeoutFailClosed | solverFailClosed
  deriving DecidableEq, Repr

def wdClassifyVerdict (enabled : Bool) (elapsedMs slowMs timeoutMs : Nat) (decisive toOrRl : Bool) : WdVerdict :=
  if toOrRl then .hardTimeoutFailClosed
  else if enabled && timeoutMs > 0 && elapsedMs ≥ timeoutMs then .hardTimeoutFailClosed
  else if !decisive then .solverFailClosed
  else if !enabled || elapsedMs < slowMs then .clean
  else .slowWarning

theorem wd_verdict_timeout_always_fail_closed (en : Bool) (el sl to : Nat) (dec : Bool) :
    wdClassifyVerdict en el sl to dec true = .hardTimeoutFailClosed := by
  simp [wdClassifyVerdict]

theorem wd_verdict_indecisive_never_clean (en : Bool) (el sl to : Nat) (tr : Bool) :
    wdClassifyVerdict en el sl to false tr ≠ .clean := by
  unfold wdClassifyVerdict
  cases tr <;> simp
  · split <;> simp

theorem wd_verdict_elapsed_ge_timeout_fail_closed (el sl to : Nat) (dec tr : Bool)
    (hto : to > 0) (hge : el ≥ to) :
    wdClassifyVerdict true el sl to dec tr = .hardTimeoutFailClosed := by
  unfold wdClassifyVerdict
  cases tr
  · have h1 : decide (to > 0) = true := decide_eq_true hto
    have h2 : decide (el ≥ to) = true := decide_eq_true hge
    simp [h1, h2]
  · rfl

theorem wd_verdict_slow_warning_exact (el sl to : Nat) (hlo : el ≥ sl) (hlt : to = 0 ∨ el < to) :
    wdClassifyVerdict true el sl to true false = .slowWarning := by
  unfold wdClassifyVerdict
  have hnot : ¬(to > 0 ∧ el ≥ to) := by omega
  have h1 : (decide (to > 0) && decide (el ≥ to)) = false := by
    cases hto : decide (to > 0) <;> cases hge : decide (el ≥ to)
    · rfl
    · rfl
    · rfl
    · simp only [decide_eq_true_eq] at hto hge; omega
  have h2 : decide (el < sl) = false := decide_eq_false (by omega)
  simp [h1, h2]

-- =========================================================================
-- Chapter 2: Backend IR/MIR/MC Verification Invariants (`backend/verify/`)
-- =========================================================================

/-- Model of `backend/verify/stack_wcsu.taut` worst-case stack usage algebra. -/
def wcsuStepCall (callerFrame calleeWcsu : Nat) : Nat := callerFrame + calleeWcsu
def wcsuStepTail (callerFrame calleeWcsu : Nat) : Nat := max callerFrame calleeWcsu
def effectiveFrameLimit (rawLimit defaultLimit : Nat) : Nat :=
  if rawLimit > 0 then rawLimit else defaultLimit
def stackBudgetViolated (limit usage : Nat) : Bool := decide (limit > 0 ∧ usage > limit)
def stackSccIsGrowing (hasCycle : Bool) (maxCycleWeight : Nat) : Bool := hasCycle && decide (maxCycleWeight > 0)

theorem wcsu_call_ge_caller (f c : Nat) : f ≤ wcsuStepCall f c := by
  unfold wcsuStepCall; omega

theorem wcsu_call_ge_callee (f c : Nat) : c ≤ wcsuStepCall f c := by
  unfold wcsuStepCall; omega

theorem wcsu_call_monotone (f1 f2 c1 c2 : Nat) (hf : f1 ≤ f2) (hc : c1 ≤ c2) :
    wcsuStepCall f1 c1 ≤ wcsuStepCall f2 c2 := by
  unfold wcsuStepCall; omega

theorem wcsu_tail_le_call (f c : Nat) : wcsuStepTail f c ≤ wcsuStepCall f c := by
  unfold wcsuStepTail wcsuStepCall; omega

theorem wcsu_tail_comm (f c : Nat) : wcsuStepTail f c = wcsuStepTail c f := by
  unfold wcsuStepTail; omega

theorem wcsu_tail_assoc (a b c : Nat) :
    wcsuStepTail (wcsuStepTail a b) c = wcsuStepTail a (wcsuStepTail b c) := by
  unfold wcsuStepTail; omega

theorem wcsu_tail_self_idempotent (f : Nat) : wcsuStepTail f f = f := by
  unfold wcsuStepTail; omega

theorem wcsu_tail_o1_chain (f : Nat) :
    ∀ k : Nat, Nat.rec f (fun _ acc => wcsuStepTail f acc) k = f := by
  intro k
  induction k with
  | zero => rfl
  | succ n ih => simp [ih, wcsu_tail_self_idempotent]

theorem wcsu_effective_limit_pos (raw defL : Nat) (hd : defL > 0) :
    effectiveFrameLimit raw defL > 0 := by
  unfold effectiveFrameLimit; split <;> omega

theorem wcsu_effective_limit_uses_raw (raw defL : Nat) (hr : raw > 0) :
    effectiveFrameLimit raw defL = raw := by
  unfold effectiveFrameLimit; simp [hr]

theorem wcsu_effective_limit_fallback_zero (defL : Nat) :
    effectiveFrameLimit 0 defL = defL := by
  simp [effectiveFrameLimit]

theorem wcsu_budget_zero_disabled (u : Nat) : stackBudgetViolated 0 u = false := by
  simp [stackBudgetViolated]

theorem wcsu_budget_at_limit_ok (lim : Nat) : stackBudgetViolated lim lim = false := by
  unfold stackBudgetViolated; simp

theorem wcsu_budget_over_limit_violated (lim u : Nat) (hl : lim > 0) (hu : u > lim) :
    stackBudgetViolated lim u = true := by
  unfold stackBudgetViolated; simp; omega

theorem wcsu_budget_monotone (lim u1 u2 : Nat) (hle : u1 ≤ u2)
    (h : stackBudgetViolated lim u1 = true) :
    stackBudgetViolated lim u2 = true := by
  unfold stackBudgetViolated at h ⊢
  simp only [decide_eq_true_eq] at h ⊢; omega

theorem wcsu_scc_acyclic_never_growing (w : Nat) : stackSccIsGrowing false w = false := by
  simp [stackSccIsGrowing]

theorem wcsu_scc_zero_weight_tailrec_bounded : stackSccIsGrowing true 0 = false := rfl

theorem wcsu_scc_pos_weight_cycle_growing (w : Nat) (hw : w > 0) :
    stackSccIsGrowing true w = true := by
  unfold stackSccIsGrowing; simp; omega

/-- Model of `backend/verify/loop_witness.taut` (`D-81` optimality bracket & AArch64 classifiers). -/
inductive MoveOptStatus where
  | optimalWithin | boundedGap | contradiction
  deriving DecidableEq, Repr

structure LoopMovBracket where
  status : MoveOptStatus
  gap    : Int
  saved  : Int
  deriving DecidableEq, Repr

def certifyLoopMovBracket (c0 lRaw uEmit : Int) : LoopMovBracket :=
  let bad := c0 < 0 || lRaw < 0 || uEmit < 0 || lRaw > uEmit || lRaw > c0
  if bad then
    { status := .contradiction, gap := -1, saved := 0 }
  else if lRaw == uEmit then
    { status := .optimalWithin, gap := 0, saved := c0 - uEmit }
  else
    { status := .boundedGap, gap := uEmit - lRaw, saved := c0 - uEmit }

theorem loop_mov_bracket_optimal_exact (c0 l : Int) (hc : 0 ≤ c0) (hl : 0 ≤ l) (hle : l ≤ c0) :
    (certifyLoopMovBracket c0 l l).status = .optimalWithin ∧
    (certifyLoopMovBracket c0 l l).gap = 0 ∧
    (certifyLoopMovBracket c0 l l).saved = c0 - l := by
  unfold certifyLoopMovBracket
  have h1 : decide (c0 < 0) = false := decide_eq_false (by omega)
  have h2 : decide (l < 0) = false := decide_eq_false (by omega)
  have h4 : decide (l > c0) = false := decide_eq_false (by omega)
  simp [h1, h2, h4]

theorem loop_mov_bracket_bounded_gap_exact (c0 l u : Int)
    (hc : 0 ≤ c0) (hl : 0 ≤ l) (hlu : l < u) (hlc : l ≤ c0) :
    (certifyLoopMovBracket c0 l u).status = .boundedGap ∧
    (certifyLoopMovBracket c0 l u).gap = u - l ∧
    (certifyLoopMovBracket c0 l u).gap > 0 := by
  unfold certifyLoopMovBracket
  have h1 : decide (c0 < 0) = false := decide_eq_false (by omega)
  have h2 : decide (l < 0) = false := decide_eq_false (by omega)
  have h3 : decide (u < 0) = false := decide_eq_false (by omega)
  have h4 : decide (l > u) = false := decide_eq_false (by omega)
  have h5 : decide (l > c0) = false := decide_eq_false (by omega)
  have hne : (l == u) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp [h1, h2, h3, h4, h5, hne]; omega

theorem loop_mov_bracket_neg_l_gt_u (c0 l u : Int) (h : l > u) :
    (certifyLoopMovBracket c0 l u).status = .contradiction ∧
    (certifyLoopMovBracket c0 l u).gap = -1 := by
  unfold certifyLoopMovBracket
  have h4 : decide (l > u) = true := decide_eq_true h
  simp [h4]

theorem loop_mov_bracket_neg_l_gt_c0 (c0 l u : Int) (h : l > c0) :
    (certifyLoopMovBracket c0 l u).status = .contradiction ∧
    (certifyLoopMovBracket c0 l u).gap = -1 := by
  unfold certifyLoopMovBracket
  have h5 : decide (l > c0) = true := decide_eq_true h
  simp [h5]

theorem loop_mov_bracket_neg_negative_input (c0 l u : Int) (h : c0 < 0 ∨ l < 0 ∨ u < 0) :
    (certifyLoopMovBracket c0 l u).status = .contradiction ∧
    (certifyLoopMovBracket c0 l u).gap = -1 := by
  unfold certifyLoopMovBracket
  rcases h with h1 | h2 | h3
  · simp [decide_eq_true h1]
  · simp [decide_eq_true h2]
  · simp [decide_eq_true h3]

theorem loop_mov_bracket_gap_eq_neg1_iff_contradiction (c0 l u : Int) :
    (certifyLoopMovBracket c0 l u).gap = -1 ↔
    (certifyLoopMovBracket c0 l u).status = .contradiction := by
  unfold certifyLoopMovBracket
  by_cases hbad : (decide (c0 < 0) || decide (l < 0) || decide (u < 0) || decide (l > u) || decide (l > c0)) = true
  · simp [hbad]
  · have hbf : (decide (c0 < 0) || decide (l < 0) || decide (u < 0) || decide (l > u) || decide (l > c0)) = false :=
      Bool.eq_false_iff.mpr hbad
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    by_cases heq : l = u
    · subst heq; simp
    · have hne : (l == u) = false := beq_eq_false_iff_ne.mpr heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hlu : ¬(l > u) := by
        intro hgt; have := decide_eq_true hgt; simp [this] at hbf
      constructor
      · intro hg; omega
      · intro hs; cases hs

/-- Models of AArch64 word classifiers in `backend/verify/loop_witness.taut`. -/
def a64IsRegMov (w : BitVec 32) : Bool := (w &&& 0x7FE0FFE0#32) == 0x2A0003E0#32
def a64IsPostIncLoad (w : BitVec 32) : Bool :=
  let rn := (w >>> 5) &&& 31#32
  (rn != 31#32) && (((w &&& 0x3B600C00#32) == 0x38400400#32) || ((w &&& 0x3BC00000#32) == 0x28C00000#32))
def a64IsShiftedImm12Alu (w : BitVec 32) : Bool := (w &&& 0x1FC00000#32) == 0x11400000#32
def a64IsCselOrCsinc (w : BitVec 32) : Bool := (w &&& 0x7FE00800#32) == 0x1A800000#32

theorem a64_reg_mov_disjoint_shifted_imm12 (w : BitVec 32) :
    !(a64IsRegMov w && a64IsShiftedImm12Alu w) := by
  unfold a64IsRegMov a64IsShiftedImm12Alu
  cases h1 : ((w &&& 0x7FE0FFE0#32) == 0x2A0003E0#32)
  · rfl
  · cases h2 : ((w &&& 0x1FC00000#32) == 0x11400000#32)
    · rfl
    · exfalso
      simp only [beq_iff_eq] at h1 h2
      have b1 := congrArg (·[24]) h1
      have b2 := congrArg (·[24]) h2
      simp only [BitVec.getElem_and] at b1 b2
      cases hx : w[24] <;> simp_all

theorem a64_reg_mov_disjoint_csel (w : BitVec 32) :
    !(a64IsRegMov w && a64IsCselOrCsinc w) := by
  unfold a64IsRegMov a64IsCselOrCsinc
  cases h1 : ((w &&& 0x7FE0FFE0#32) == 0x2A0003E0#32)
  · rfl
  · cases h2 : ((w &&& 0x7FE00800#32) == 0x1A800000#32)
    · rfl
    · exfalso
      simp only [beq_iff_eq] at h1 h2
      have b1 := congrArg (·[28]) h1
      have b2 := congrArg (·[28]) h2
      simp only [BitVec.getElem_and] at b1 b2
      cases hx : w[28] <;> simp_all

theorem a64_shifted_imm12_disjoint_csel (w : BitVec 32) :
    !(a64IsShiftedImm12Alu w && a64IsCselOrCsinc w) := by
  unfold a64IsShiftedImm12Alu a64IsCselOrCsinc
  cases h1 : ((w &&& 0x1FC00000#32) == 0x11400000#32)
  · rfl
  · cases h2 : ((w &&& 0x7FE00800#32) == 0x1A800000#32)
    · rfl
    · exfalso
      simp only [beq_iff_eq] at h1 h2
      have b1 := congrArg (·[27]) h1
      have b2 := congrArg (·[27]) h2
      simp only [BitVec.getElem_and] at b1 b2
      cases hx : w[27] <;> simp_all

theorem a64_post_inc_load_excludes_sp (w : BitVec 32)
    (hsp : ((w >>> 5) &&& 31#32) = 31#32) :
    a64IsPostIncLoad w = false := by
  simp [a64IsPostIncLoad, hsp]

theorem a64_reg_mov_disjoint_post_inc_load (w : BitVec 32) :
    !(a64IsRegMov w && a64IsPostIncLoad w) := by
  unfold a64IsRegMov a64IsPostIncLoad
  cases h1 : ((w &&& 0x7FE0FFE0#32) == 0x2A0003E0#32)
  · rfl
  · simp only [beq_iff_eq] at h1
    have hsp : ((w >>> 5) &&& 31#32) = 31#32 := by
      apply bv32_ext_all
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
      by_cases h5 : i < 5
      · have hbi := congrArg (fun v => v.getLsbD (5 + i)) h1
        simp only [BitVec.getLsbD_and] at hbi
        have hall : ∀ k, k < 5 →
            (0x7FE0FFE0#32).getLsbD (5 + k) = true ∧
            (0x2A0003E0#32).getLsbD (5 + k) = true ∧
            (31#32).getLsbD k = true :=
          nat_lt5_all ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
        obtain ⟨hm, hv, h31⟩ := hall i h5
        rw [hm, Bool.and_true, hv] at hbi
        rw [hbi, h31]; rfl
      · have h31 : (31#32)[i] = false := bv32_bit_false_of_lt (k := 5) (by decide) hi (by omega)
        rw [BitVec.getLsbD_eq_getElem hi, h31, Bool.and_false]
    simp [hsp]

theorem a64_shifted_imm12_disjoint_post_inc_load (w : BitVec 32) :
    !(a64IsShiftedImm12Alu w && a64IsPostIncLoad w) := by
  unfold a64IsShiftedImm12Alu a64IsPostIncLoad
  cases h1 : ((w &&& 0x1FC00000#32) == 0x11400000#32)
  · rfl
  · simp only [beq_iff_eq] at h1
    have h27 : w[27] = false := by
      have b := congrArg (·[27]) h1; simp only [BitVec.getElem_and] at b; simpa using b
    have hldr : ((w &&& 0x3B600C00#32) == 0x38400400#32) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro eq
      have b := congrArg (·[27]) eq
      simp only [BitVec.getElem_and, h27] at b
      exact absurd b (by decide)
    have hldp : ((w &&& 0x3BC00000#32) == 0x28C00000#32) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro eq
      have b := congrArg (·[27]) eq
      simp only [BitVec.getElem_and, h27] at b
      exact absurd b (by decide)
    simp [hldr, hldp]

/-- Model of `backend/verify/opt_tv.taut::opt_tv_refinement_step_ok`. -/
def optTvRefines (bTrap aTrap bPoison aPoison : Bool) (bBits aBits : Int) : Bool :=
  if bTrap then aTrap
  else !aTrap && (bPoison || (!aPoison && decide (bBits = aBits)))

theorem opt_tv_refines_refl (tr po : Bool) (bits : Int) :
    optTvRefines tr tr po po bits bits = true := by
  cases tr <;> cases po <;> simp [optTvRefines]

theorem opt_tv_refines_trans (t1 t2 t3 p1 p2 p3 : Bool) (v1 v2 v3 : Int)
    (h12 : optTvRefines t1 t2 p1 p2 v1 v2 = true)
    (h23 : optTvRefines t2 t3 p2 p3 v2 v3 = true) :
    optTvRefines t1 t3 p1 p3 v1 v3 = true := by
  cases t1 <;> cases t2 <;> cases t3 <;> cases p1 <;> cases p2 <;> cases p3 <;>
    simp_all [optTvRefines]

theorem opt_tv_refines_trap_equiv (bt at_ bp ap : Bool) (bv av : Int)
    (h : optTvRefines bt at_ bp ap bv av = true) : bt = at_ := by
  cases bt <;> cases at_ <;> simp_all [optTvRefines]

theorem opt_tv_neg_trap_dropped (bp ap : Bool) (bv av : Int) :
    optTvRefines true false bp ap bv av = false := rfl

theorem opt_tv_neg_trap_introduced (bp ap : Bool) (bv av : Int) :
    optTvRefines false true bp ap bv av = false := rfl

theorem opt_tv_neg_poison_introduced (bv av : Int) :
    optTvRefines false false false true bv av = false := rfl

theorem opt_tv_neg_bit_mismatch (bv av : Int) (hne : bv ≠ av) :
    optTvRefines false false false false bv av = false := by
  simp [optTvRefines, hne]

theorem opt_tv_poison_refined_by_any_nonpoison (bv av : Int) :
    optTvRefines false false true false bv av = true := rfl

/-- Model of `backend/verify/par_verify.taut` earliest-error selection (schedule independence). -/
def selectMinIdx : List (Nat × String) → Option (Nat × String)
  | [] => none
  | x :: xs =>
      match selectMinIdx xs with
      | none => some x
      | some y => if x.1 ≤ y.1 then some x else some y

theorem par_verify_select_min_nil : selectMinIdx [] = none := rfl

theorem par_verify_select_min_single (p : Nat × String) : selectMinIdx [p] = some p := rfl

theorem par_verify_select_min_le_all (xs : List (Nat × String)) (m : Nat × String)
    (hm : selectMinIdx xs = some m) :
    ∀ x ∈ xs, m.1 ≤ x.1 := by
  induction xs generalizing m with
  | nil => simp [selectMinIdx] at hm
  | cons a rest ih =>
      simp only [selectMinIdx] at hm
      cases hrec : selectMinIdx rest with
      | none =>
          rw [hrec] at hm
          injection hm with heq
          subst heq
          intro x hx
          cases hx with
          | head => exact Nat.le_refl _
          | tail _ hmem =>
              cases rest with
              | nil => cases hmem
              | cons b bs =>
                  have hne : selectMinIdx (b :: bs) ≠ none := by
                    simp only [selectMinIdx]
                    cases selectMinIdx bs with
                    | none => simp
                    | some y => by_cases h : b.1 ≤ y.1 <;> simp [h]
                  exact absurd hrec hne
      | some y =>
          rw [hrec] at hm
          have hy := ih y hrec
          by_cases hle : a.1 ≤ y.1
          · simp only [hle, ↓reduceIte] at hm
            injection hm with heq; subst heq
            intro x hx
            cases hx with
            | head => exact Nat.le_refl _
            | tail _ hmem => exact Nat.le_trans hle (hy x hmem)
          · simp only [hle, ↓reduceIte] at hm
            injection hm with heq; subst heq
            intro x hx
            cases hx with
            | head => omega
            | tail _ hmem => exact hy x hmem

theorem par_verify_select_min_mem (xs : List (Nat × String)) (m : Nat × String)
    (hm : selectMinIdx xs = some m) : m ∈ xs := by
  induction xs generalizing m with
  | nil => simp [selectMinIdx] at hm
  | cons a rest ih =>
      simp only [selectMinIdx] at hm
      cases hrec : selectMinIdx rest with
      | none =>
          rw [hrec] at hm; injection hm with heq; subst heq; exact List.Mem.head _
      | some y =>
          rw [hrec] at hm
          by_cases hle : a.1 ≤ y.1
          · simp only [hle, ↓reduceIte] at hm
            injection hm with heq; subst heq; exact List.Mem.head _
          · simp only [hle, ↓reduceIte] at hm
            injection hm with heq; subst heq; exact List.Mem.tail _ (ih y hrec)

theorem par_verify_select_min_some_of_nonempty (xs : List (Nat × String)) (hne : xs ≠ []) :
    ∃ m, selectMinIdx xs = some m := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons a rest =>
      simp only [selectMinIdx]
      cases selectMinIdx rest with
      | none => exact ⟨a, rfl⟩
      | some y =>
          by_cases hle : a.1 ≤ y.1
          · exact ⟨a, by simp [hle]⟩
          · exact ⟨y, by simp [hle]⟩

theorem par_verify_unique_min_schedule_independent (xs ys : List (Nat × String))
    (m1 m2 : Nat × String)
    (h1 : selectMinIdx xs = some m1) (h2 : selectMinIdx ys = some m2)
    (hset : ∀ x, x ∈ xs ↔ x ∈ ys) :
    m1.1 = m2.1 := by
  have h1_in_y : m1 ∈ ys := (hset m1).mp (par_verify_select_min_mem xs m1 h1)
  have h2_in_x : m2 ∈ xs := (hset m2).mpr (par_verify_select_min_mem ys m2 h2)
  have hle1 : m1.1 ≤ m2.1 := par_verify_select_min_le_all xs m1 h1 m2 h2_in_x
  have hle2 : m2.1 ≤ m1.1 := par_verify_select_min_le_all ys m2 h2 m1 h1_in_y
  omega

/-- Topological order invariant for `verify/leaf_mc_dag.taut::leaf_mc_topo_order`. -/
def isTopoOrder (rank : Nat → Nat) (edges : List (Nat × Nat)) : Prop :=
  ∀ e ∈ edges, rank e.1 < rank e.2

theorem topo_order_forbids_self_loop (rank : Nat → Nat) (u : Nat) (edges : List (Nat × Nat))
    (h : isTopoOrder rank edges) : (u, u) ∉ edges := by
  intro hmem
  have hlt : rank u < rank u := h (u, u) hmem
  omega

theorem topo_order_forbids_2cycle (rank : Nat → Nat) (u v : Nat) (edges : List (Nat × Nat))
    (h : isTopoOrder rank edges) (huv : (u, v) ∈ edges) : (v, u) ∉ edges := by
  intro hvu
  have h1 : rank u < rank v := h (u, v) huv
  have h2 : rank v < rank u := h (v, u) hvu
  omega

theorem topo_order_forbids_3cycle (rank : Nat → Nat) (a b c : Nat) (edges : List (Nat × Nat))
    (h : isTopoOrder rank edges) (hab : (a, b) ∈ edges) (hbc : (b, c) ∈ edges) :
    (c, a) ∉ edges := by
  intro hca
  have h1 : rank a < rank b := h (a, b) hab
  have h2 : rank b < rank c := h (b, c) hbc
  have h3 : rank c < rank a := h (c, a) hca
  omega

theorem topo_order_sublist (rank : Nat → Nat) (e1 e2 : List (Nat × Nat))
    (hsub : ∀ e, e ∈ e1 → e ∈ e2) (h : isTopoOrder rank e2) : isTopoOrder rank e1 :=
  fun e he => h e (hsub e he)

theorem topo_order_nil (rank : Nat → Nat) : isTopoOrder rank [] := by
  intro e he; cases he

-- =========================================================================
-- Chapter 3: Linker Relocation, Section Layout, Address-Significance & Pipeline Safety
-- (`backend/link/`, `backend/pipeline/`)
-- =========================================================================

/-- Model of ARM64 `ADRP` (`PAGE21`) encoding & decoding (`backend/link/link_verify.taut`). -/
def encA64Adrp (rd : BitVec 32) (imm21 : BitVec 32) : BitVec 32 :=
  let immlo := imm21 &&& 3#32
  let immhi := (imm21 >>> 2) &&& 0x7ffff#32
  0x90000000#32 ||| (immlo <<< 29) ||| (immhi <<< 5) ||| (rd &&& 31#32)

def decA64AdrpImm21U (w : BitVec 32) : BitVec 32 :=
  let immlo := (w >>> 29) &&& 3#32
  let immhi := (w >>> 5) &&& 0x7ffff#32
  (immhi <<< 2) ||| immlo

theorem link_a64_adrp_opcode_valid (rd imm21 : BitVec 32) :
    (encA64Adrp rd imm21 &&& 0x9f000000#32) = 0x90000000#32 := by
  apply bv32_ext_all
  refine nat_lt32_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (unfold encA64Adrp; simp)

theorem link_a64_adrp_rd_preserved (rd imm21 : BitVec 32) :
    (encA64Adrp rd imm21 &&& 31#32) = (rd &&& 31#32) := by
  apply bv32_ext_all
  refine nat_lt32_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (unfold encA64Adrp; simp)

theorem link_a64_adrp_imm21_roundtrip (rd imm21 : BitVec 32) :
    decA64AdrpImm21U (encA64Adrp rd imm21) = (imm21 &&& 0x1fffff#32) := by
  apply bv32_ext_all
  refine nat_lt32_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (unfold decA64AdrpImm21U encA64Adrp; simp)

/-- Model of ARM64 `PAGEOFF12` patching (`ADD` / scaled `LDR`/`STR`) (`backend/link/link_verify.taut`). -/
def patchA64Pageoff12 (origW imm12 : BitVec 32) : BitVec 32 :=
  (origW &&& 0xffc003ff#32) ||| ((imm12 &&& 4095#32) <<< 10)

theorem link_a64_pageoff12_preserves_op_rd_rn (origW imm12 : BitVec 32) :
    (patchA64Pageoff12 origW imm12 &&& 0xffc003ff#32) = (origW &&& 0xffc003ff#32) := by
  apply bv32_ext_all
  refine nat_lt32_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (unfold patchA64Pageoff12; simp)

theorem link_a64_pageoff12_imm12_roundtrip (origW imm12 : BitVec 32) :
    ((patchA64Pageoff12 origW imm12 >>> 10) &&& 4095#32) = (imm12 &&& 4095#32) := by
  apply bv32_ext_all
  refine nat_lt32_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (unfold patchA64Pageoff12; simp)

theorem link_a64_pageoff12_preserves_is_add (origW imm12 : BitVec 32)
    (h : (origW &&& 0xffc00000#32) = 0x91000000#32) :
    (patchA64Pageoff12 origW imm12 &&& 0xffc00000#32) = 0x91000000#32 := by
  have hmask : (0xffc003ff#32 &&& 0xffc00000#32) = 0xffc00000#32 := rfl
  have hp := link_a64_pageoff12_preserves_op_rd_rn origW imm12
  calc
    patchA64Pageoff12 origW imm12 &&& 0xffc00000#32
      = patchA64Pageoff12 origW imm12 &&& (0xffc003ff#32 &&& 0xffc00000#32) := by rw [hmask]
    _ = (patchA64Pageoff12 origW imm12 &&& 0xffc003ff#32) &&& 0xffc00000#32 := by rw [BitVec.and_assoc]
    _ = (origW &&& 0xffc003ff#32) &&& 0xffc00000#32 := by rw [hp]
    _ = origW &&& (0xffc003ff#32 &&& 0xffc00000#32) := by rw [BitVec.and_assoc]
    _ = origW &&& 0xffc00000#32 := by rw [hmask]
    _ = 0x91000000#32 := h

theorem link_a64_pageoff12_preserves_is_ls (origW imm12 : BitVec 32)
    (h : (origW &&& 0x3b000000#32) = 0x39000000#32) :
    (patchA64Pageoff12 origW imm12 &&& 0x3b000000#32) = 0x39000000#32 := by
  have hmask : (0xffc003ff#32 &&& 0x3b000000#32) = 0x3b000000#32 := rfl
  have hp := link_a64_pageoff12_preserves_op_rd_rn origW imm12
  calc
    patchA64Pageoff12 origW imm12 &&& 0x3b000000#32
      = patchA64Pageoff12 origW imm12 &&& (0xffc003ff#32 &&& 0x3b000000#32) := by rw [hmask]
    _ = (patchA64Pageoff12 origW imm12 &&& 0xffc003ff#32) &&& 0x3b000000#32 := by rw [BitVec.and_assoc]
    _ = (origW &&& 0xffc003ff#32) &&& 0x3b000000#32 := by rw [hp]
    _ = origW &&& (0xffc003ff#32 &&& 0x3b000000#32) := by rw [BitVec.and_assoc]
    _ = origW &&& 0x3b000000#32 := by rw [hmask]
    _ = 0x39000000#32 := h

theorem link_a64_pageoff12_scale_exact (lo12 shift : Nat) (hlo : lo12 < 4096) (_hsh : shift ≤ 4)
    (halign : lo12 % 2 ^ shift = 0) :
    (lo12 / 2 ^ shift) * 2 ^ shift = lo12 ∧ lo12 / 2 ^ shift < 4096 := by
  have hdiv := Nat.div_add_mod lo12 (2 ^ shift)
  rw [halign, Nat.add_zero, Nat.mul_comm] at hdiv
  exact ⟨hdiv, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlo⟩

/-- Model of ARM64 `RELOC_TAIL_PC` (`B`) vs `RELOC_CALL_PC` (`BL`) (`backend/link/link_verify.taut`). -/
def encA64Branch (isCall : Bool) (imm26 : BitVec 32) : BitVec 32 :=
  (if isCall then 0x94000000#32 else 0x14000000#32) ||| (imm26 &&& 0x03ffffff#32)

theorem link_a64_tail_reloc_is_b (imm26 : BitVec 32) :
    (encA64Branch false imm26 &&& 0xfc000000#32) = 0x14000000#32 := by
  apply bv32_ext_all
  refine nat_lt32_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (unfold encA64Branch; simp)

theorem link_a64_call_reloc_is_bl (imm26 : BitVec 32) :
    (encA64Branch true imm26 &&& 0xfc000000#32) = 0x94000000#32 := by
  apply bv32_ext_all
  refine nat_lt32_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (unfold encA64Branch; simp)

theorem link_a64_b_bl_disjoint (imm1 imm2 : BitVec 32) :
    encA64Branch false imm1 ≠ encA64Branch true imm2 := by
  intro h
  have b := congrArg (·[31]) h
  unfold encA64Branch at b
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getElem_or, BitVec.getElem_and] at b
  have h0 : (0x14000000#32)[31] = false := rfl
  have h1 : (0x94000000#32)[31] = true := rfl
  have hm : (0x03ffffff#32)[31] = false := rfl
  rw [h0, h1, hm] at b
  simp at b

theorem link_a64_branch_imm26_roundtrip (isCall : Bool) (imm26 : BitVec 32) :
    (encA64Branch isCall imm26 &&& 0x03ffffff#32) = (imm26 &&& 0x03ffffff#32) := by
  cases isCall <;> (
    apply bv32_ext_all
    refine nat_lt32_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals (unfold encA64Branch; simp)
  )

/-- Model of `verify_data_relocs_consumed` & `verify_dyn_bss_alignment` (`VF-13` P0-14 / P1-10). -/
def dataRelocsConsumedOk (patchedRo totalRo patchedRw totalRw : Nat) : Bool :=
  (patchedRo == totalRo) && (patchedRw == totalRw)

theorem link_data_relocs_consumed_iff (pr tr pw tw : Nat) :
    dataRelocsConsumedOk pr tr pw tw = true ↔ (pr = tr ∧ pw = tw) := by
  simp [dataRelocsConsumedOk]

theorem link_data_relocs_neg_dropped_ro (pr tr pw tw : Nat) (h : pr < tr) :
    dataRelocsConsumedOk pr tr pw tw = false := by
  simp only [dataRelocsConsumedOk, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  left; omega

theorem link_data_relocs_neg_dropped_rw (pr tr pw tw : Nat) (h : pw < tw) :
    dataRelocsConsumedOk pr tr pw tw = false := by
  simp only [dataRelocsConsumedOk, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  right; omega

def dynBssAlignOk (bssSize bssVa bssAlign : Nat) : Bool :=
  !(bssSize > 0 && bssAlign > 1 && (bssVa % bssAlign != 0))

theorem link_dyn_bss_empty_always_ok (va al : Nat) : dynBssAlignOk 0 va al = true := by
  simp [dynBssAlignOk]

theorem link_dyn_bss_align1_always_ok (sz va : Nat) : dynBssAlignOk sz va 1 = true := by
  simp [dynBssAlignOk]

theorem link_dyn_bss_aligned_ok (sz va al : Nat) (hmod : va % al = 0) :
    dynBssAlignOk sz va al = true := by
  simp [dynBssAlignOk, hmod]

theorem link_dyn_bss_neg_misaligned (sz va al : Nat) (hsz : sz > 0) (hal : al > 1) (hmod : va % al ≠ 0) :
    dynBssAlignOk sz va al = false := by
  unfold dynBssAlignOk
  simp [hsz, hal, hmod]

/-- Model of `backend/link/exe_common.taut` page alignment (`Page4K = 4096`, `Page16K = 16384`). -/
def alignUp (v a : Nat) : Nat :=
  if a ≤ 1 then v
  else
    let r := v % a
    if r = 0 then v else v + (a - r)

theorem align_up_ge (v a : Nat) : v ≤ alignUp v a := by
  unfold alignUp
  by_cases ha : a ≤ 1
  · simp [ha]
  · simp only [ha, ↓reduceIte]
    by_cases hr : v % a = 0
    · simp [hr]
    · simp only [hr, ↓reduceIte]; omega

theorem align_up_lt_add (v a : Nat) (ha : a ≥ 1) : alignUp v a < v + a := by
  unfold alignUp
  by_cases ha1 : a ≤ 1
  · simp only [ha1, ↓reduceIte]; omega
  · simp only [ha1, ↓reduceIte]
    have hlt : v % a < a := Nat.mod_lt v (by omega)
    by_cases hr : v % a = 0
    · simp only [hr, ↓reduceIte]; omega
    · simp only [hr, ↓reduceIte]; omega

theorem align_up_divisible (v a : Nat) (ha : a ≥ 1) : alignUp v a % a = 0 := by
  unfold alignUp
  by_cases ha1 : a ≤ 1
  · have hae : a = 1 := by omega
    subst hae; simp only [Nat.le_refl, ↓reduceIte, Nat.mod_one]
  · simp only [ha1, ↓reduceIte]
    by_cases hr : v % a = 0
    · simp only [hr, ↓reduceIte]
    · simp only [hr, ↓reduceIte]
      have hlt : v % a < a := Nat.mod_lt v (by omega)
      have hsum : v + (a - v % a) = (v / a + 1) * a := by
        have hdm := Nat.div_add_mod v a
        have hm : (v / a + 1) * a = a * (v / a) + a := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      rw [hsum, Nat.mul_mod_left]

theorem align_up_idempotent (v a : Nat) (ha : a ≥ 1) : alignUp (alignUp v a) a = alignUp v a := by
  have hmod := align_up_divisible v a ha
  unfold alignUp
  by_cases ha1 : a ≤ 1
  · simp only [ha1, ↓reduceIte]
  · simp only [ha1, ↓reduceIte]
    have hmod' : (if v % a = 0 then v else v + (a - v % a)) % a = 0 := by
      unfold alignUp at hmod; simp only [ha1, ↓reduceIte] at hmod; exact hmod
    simp only [hmod', ↓reduceIte]

theorem align_up_monotone (v1 v2 a : Nat) (ha : a ≥ 1) (hle : v1 ≤ v2) :
    alignUp v1 a ≤ alignUp v2 a := by
  have h1 := align_up_ge v1 a
  have h2 := align_up_ge v2 a
  have hm1 := align_up_divisible v1 a ha
  have hm2 := align_up_divisible v2 a ha
  have hlt1 := align_up_lt_add v1 a ha
  by_cases hle_res : alignUp v1 a ≤ alignUp v2 a
  · exact hle_res
  · exfalso
    have hstrict : alignUp v2 a < alignUp v1 a := by omega
    have hdiv1 : alignUp v1 a = a * (alignUp v1 a / a) := by
      have := Nat.div_add_mod (alignUp v1 a) a; omega
    have hdiv2 : alignUp v2 a = a * (alignUp v2 a / a) := by
      have := Nat.div_add_mod (alignUp v2 a) a; omega
    have hq : alignUp v2 a / a + 1 ≤ alignUp v1 a / a := by
      by_cases hnq : alignUp v2 a / a + 1 ≤ alignUp v1 a / a
      · exact hnq
      · have hle_q : alignUp v1 a / a ≤ alignUp v2 a / a := by omega
        have hmul_q : a * (alignUp v1 a / a) ≤ a * (alignUp v2 a / a) := Nat.mul_le_mul_left a hle_q
        omega
    have hdiff : alignUp v2 a + a ≤ alignUp v1 a := by
      have hmul := Nat.mul_le_mul_left a hq
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    omega

theorem align_up_page4k_divisible (v : Nat) : alignUp v 4096 % 4096 = 0 :=
  align_up_divisible v 4096 (by omega)

theorem align_up_page16k_divisible (v : Nat) : alignUp v 16384 % 16384 = 0 :=
  align_up_divisible v 16384 (by omega)

theorem align_up_page16k_implies_page4k (v : Nat) : alignUp v 16384 % 4096 = 0 := by
  have h16 := align_up_page16k_divisible v
  omega

/-- Model of `backend/link/direct_exe.taut::direct_exe_select_mode` & `direct_exe_entry_safe_after_icf`. -/
inductive DirectExeMode where
  | pureDirectFastPath | externalObjMerged | dynamicLinked
  deriving DecidableEq, Repr

def directExeSelectMode (hasExt useDyn : Bool) : DirectExeMode :=
  if useDyn then .dynamicLinked else if hasExt then .externalObjMerged else .pureDirectFastPath

theorem direct_exe_mode_pure_fastpath :
    directExeSelectMode false false = .pureDirectFastPath := rfl

theorem direct_exe_mode_ext_merged :
    directExeSelectMode true false = .externalObjMerged := rfl

theorem direct_exe_mode_dynamic_priority (hasExt : Bool) :
    directExeSelectMode hasExt true = .dynamicLinked := rfl

def directExeEntrySafe (before after : Bool) (off len : Int) : Bool :=
  before && after && decide (0 ≤ off ∧ off < len)

theorem direct_exe_entry_safe_iff (b a : Bool) (off len : Int) :
    directExeEntrySafe b a off len = true ↔ (b = true ∧ a = true ∧ 0 ≤ off ∧ off < len) := by
  cases b <;> cases a <;> simp [directExeEntrySafe]

theorem direct_exe_entry_neg_dropped_after_icf (b : Bool) (off len : Int) :
    directExeEntrySafe b false off len = false := by
  cases b <;> simp [directExeEntrySafe]

theorem direct_exe_entry_neg_oob (b a : Bool) (off len : Int) (hoob : off < 0 ∨ off ≥ len) :
    directExeEntrySafe b a off len = false := by
  cases b <;> cases a <;> simp [directExeEntrySafe] <;> omega

/-- Model of `backend/link/lazy_lib.taut::lazy_kir_dedup_fn_foldable`. -/
def lazyKirDedupFoldable (isExt isRoot isAddrTaken hasSpec exactEq : Bool) : Bool :=
  !isExt && !isRoot && !isAddrTaken && !hasSpec && exactEq

theorem lazy_dedup_iff_exact (e r a s q : Bool) :
    lazyKirDedupFoldable e r a s q = true ↔
      (e = false ∧ r = false ∧ a = false ∧ s = false ∧ q = true) := by
  cases e <;> cases r <;> cases a <;> cases s <;> cases q <;> decide

theorem lazy_dedup_neg_extern (r a s q : Bool) : lazyKirDedupFoldable true r a s q = false := rfl
theorem lazy_dedup_neg_root (e a s q : Bool) : lazyKirDedupFoldable e true a s q = false := by
  cases e <;> rfl
theorem lazy_dedup_neg_addr_taken (e r s q : Bool) : lazyKirDedupFoldable e r true s q = false := by
  cases e <;> cases r <;> rfl
theorem lazy_dedup_neg_special_sym (e r a q : Bool) : lazyKirDedupFoldable e r a true q = false := by
  cases e <;> cases r <;> cases a <;> rfl
theorem lazy_dedup_neg_body_diff (e r a s : Bool) : lazyKirDedupFoldable e r a s false = false := by
  cases e <;> cases r <;> cases a <;> cases s <;> rfl

/-- Model of `backend/link/cabi_merge.taut::lnk_cabi_remap_attr` bitfield roundtrip. -/
def cabiRemapAttr (pa : BitVec 32) (newSid : BitVec 32) : BitVec 32 :=
  (pa &&& 0x0000ffff#32) ||| ((newSid &&& 0x0000ffff#32) <<< 16)

theorem cabi_remap_attr_preserves_low16 (pa sid : BitVec 32) :
    (cabiRemapAttr pa sid &&& 0x0000ffff#32) = (pa &&& 0x0000ffff#32) := by
  apply bv32_ext_all
  refine nat_lt32_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (unfold cabiRemapAttr; simp)

theorem cabi_remap_attr_sid_roundtrip (pa sid : BitVec 32) :
    ((cabiRemapAttr pa sid >>> 16) &&& 0x0000ffff#32) = (sid &&& 0x0000ffff#32) := by
  apply bv32_ext_all
  refine nat_lt32_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (unfold cabiRemapAttr; simp)

theorem cabi_remap_attr_compose (pa s1 s2 : BitVec 32) :
    cabiRemapAttr (cabiRemapAttr pa s1) s2 = cabiRemapAttr pa s2 := by
  apply bv32_ext_all
  refine nat_lt32_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (unfold cabiRemapAttr; simp)

theorem cabi_remap_attr_identity (pa : BitVec 32) :
    cabiRemapAttr pa (pa >>> 16) = pa := by
  apply bv32_ext_all
  refine nat_lt32_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (unfold cabiRemapAttr; simp)

/-- Model of `backend/pipeline/fn_byte_cache.taut::fn_byte_cache_verify_verdict`. -/
def fbcVerifyVerdict (isVerify sealOk : Bool) (diffBytes : Int) : Bool :=
  if !sealOk then false
  else if isVerify then decide (diffBytes = 0)
  else true

theorem fbc_verdict_neg_tampered_seal (v : Bool) (d : Int) :
    fbcVerifyVerdict v false d = false := rfl

theorem fbc_verdict_verify_mode_iff (sealOk : Bool) (d : Int) :
    fbcVerifyVerdict true sealOk d = true ↔ (sealOk = true ∧ d = 0) := by
  cases sealOk <;> simp [fbcVerifyVerdict]

theorem fbc_verdict_rw_mode_iff (sealOk : Bool) (d : Int) :
    fbcVerifyVerdict false sealOk d = true ↔ sealOk = true := by
  cases sealOk <;> simp [fbcVerifyVerdict]

theorem fbc_verdict_neg_nonzero_diff (d : Int) (hd : d ≠ 0) :
    fbcVerifyVerdict true true d = false := by
  simp [fbcVerifyVerdict, hd]

/-- Model of `libkova/libkova.taut::libkova_err_code_for_target` & `backend/pipeline/driver.taut::resolve_target_id`. -/
def libkovaErrCodeForTarget (tid : Int) : Int :=
  match tid with
  | 1 => -11 | 2 => -12 | 3 => -13 | 4 => -14 | 5 => -15
  | 6 => -16 | 7 => -17 | 8 => -18 | 9 => -21 | 10 => -23
  | 11 => -25 | 12 => -26 | 13 => -27 | 14 => -27 | 15 => -27
  | _ => -10

theorem libkova_err_code_always_negative (tid : Int) :
    libkovaErrCodeForTarget tid ≤ -10 := by
  unfold libkovaErrCodeForTarget
  split <;> omega

theorem libkova_err_code_distinct_primary :
    libkovaErrCodeForTarget 1 ≠ libkovaErrCodeForTarget 5 ∧
    libkovaErrCodeForTarget 1 ≠ libkovaErrCodeForTarget 6 ∧
    libkovaErrCodeForTarget 5 ≠ libkovaErrCodeForTarget 6 ∧
    libkovaErrCodeForTarget 9 ≠ libkovaErrCodeForTarget 10 := by
  decide

theorem libkova_err_code_unknown_is_neg10 (tid : Int) (h : tid ≤ 0 ∨ tid ≥ 16) :
    libkovaErrCodeForTarget tid = -10 := by
  unfold libkovaErrCodeForTarget
  split <;> omega

-- =========================================================================
-- Chapter 4: TCK Cross-Arch Conformance & `libkova` C-ABI Boundary Safety
-- (`tck/`, `libkova/`)
-- =========================================================================

/-- Two's-complement 32-bit/16-bit/8-bit narrowing helpers (`tck/sim_*.taut`). -/
def simU32 (v : Int) : Int := v % 4294967296
def simS32 (v : Int) : Int :=
  let u := simU32 v
  if u ≥ 2147483648 then u - 4294967296 else u
def simS16 (v : Int) : Int :=
  let u := v % 65536
  if u ≥ 32768 then u - 65536 else u
def simS8 (v : Int) : Int :=
  let u := v % 256
  if u ≥ 128 then u - 256 else u

theorem tck_u32_range (v : Int) : 0 ≤ simU32 v ∧ simU32 v < 4294967296 := by
  unfold simU32; omega

theorem tck_s32_range (v : Int) : -2147483648 ≤ simS32 v ∧ simS32 v ≤ 2147483647 := by
  unfold simS32 simU32; by_cases h : v % 4294967296 ≥ 2147483648 <;> simp only [h, ↓reduceIte] <;> omega

theorem tck_s16_range (v : Int) : -32768 ≤ simS16 v ∧ simS16 v ≤ 32767 := by
  unfold simS16; by_cases h : v % 65536 ≥ 32768 <;> simp only [h, ↓reduceIte] <;> omega

theorem tck_s8_range (v : Int) : -128 ≤ simS8 v ∧ simS8 v ≤ 127 := by
  unfold simS8; by_cases h : v % 256 ≥ 128 <;> simp only [h, ↓reduceIte] <;> omega

theorem tck_u32_idempotent (v : Int) : simU32 (simU32 v) = simU32 v := by
  unfold simU32; omega

theorem tck_s32_idempotent (v : Int) : simS32 (simS32 v) = simS32 v := by
  unfold simS32 simU32
  by_cases h1 : v % 4294967296 ≥ 2147483648
  · simp only [h1, ↓reduceIte]
    have hm : (v % 4294967296 - 4294967296) % 4294967296 = v % 4294967296 := by omega
    simp only [hm, h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    have hm : (v % 4294967296) % 4294967296 = v % 4294967296 := by omega
    simp only [hm, h1, ↓reduceIte]

theorem tck_s16_idempotent (v : Int) : simS16 (simS16 v) = simS16 v := by
  unfold simS16
  by_cases h1 : v % 65536 ≥ 32768
  · simp only [h1, ↓reduceIte]
    have hm : (v % 65536 - 65536) % 65536 = v % 65536 := by omega
    simp only [hm, h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    have hm : (v % 65536) % 65536 = v % 65536 := by omega
    simp only [hm, h1, ↓reduceIte]

theorem tck_s8_idempotent (v : Int) : simS8 (simS8 v) = simS8 v := by
  unfold simS8
  by_cases h1 : v % 256 ≥ 128
  · simp only [h1, ↓reduceIte]
    have hm : (v % 256 - 256) % 256 = v % 256 := by omega
    simp only [hm, h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    have hm : (v % 256) % 256 = v % 256 := by omega
    simp only [hm, h1, ↓reduceIte]

theorem tck_u32_of_s32_eq_u32 (v : Int) : simU32 (simS32 v) = simU32 v := by
  unfold simS32 simU32; by_cases h : v % 4294967296 ≥ 2147483648 <;> simp only [h, ↓reduceIte] <;> omega

theorem tck_s32_of_u32_eq_s32 (v : Int) : simS32 (simU32 v) = simS32 v := by
  unfold simS32 simU32
  have hm : (v % 4294967296) % 4294967296 = v % 4294967296 := by omega
  simp only [hm]

theorem tck_s32_exact_in_range (v : Int) (hlo : -2147483648 ≤ v) (hhi : v ≤ 2147483647) :
    simS32 v = v := by
  unfold simS32 simU32; by_cases h : v % 4294967296 ≥ 2147483648 <;> simp only [h, ↓reduceIte] <;> omega

theorem tck_s8_exact_in_range (v : Int) (hlo : -128 ≤ v) (hhi : v ≤ 127) :
    simS8 v = v := by
  unfold simS8; by_cases h : v % 256 ≥ 128 <;> simp only [h, ↓reduceIte] <;> omega

theorem tck_s16_exact_in_range (v : Int) (hlo : -32768 ≤ v) (hhi : v ≤ 32767) :
    simS16 v = v := by
  unfold simS16; by_cases h : v % 65536 ≥ 32768 <;> simp only [h, ↓reduceIte] <;> omega

private theorem bv64_xor_sign_toNat (a : BitVec 64) :
    (a ^^^ 0x8000000000000000#64).toNat =
      if a.toNat < 2 ^ 63 then a.toNat + 2 ^ 63 else a.toNat - 2 ^ 63 := by
  rw [BitVec.toNat_xor]
  change (a.toNat ^^^ 2 ^ 63) = _
  have hlt := a.isLt
  have hbit : a.toNat.testBit 63 = decide (2 ^ 63 ≤ a.toNat) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : a.toNat < 2 ^ 63
    · have hd : a.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt h
      simp [hd]; omega
    · have hd : a.toNat / 2 ^ 63 = 1 := by omega
      simp [hd]; omega
  by_cases h : a.toNat < 2 ^ 63
  · simp only [h, ↓reduceIte]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hk : k < 63
    · have hne : decide (63 = k) = false := decide_eq_false (by omega)
      rw [hne, Bool.xor_false]
      have haddb : (a.toNat + 2 ^ 63) / 2 ^ k % 2 = a.toNat / 2 ^ k % 2 := by
        have hpow : 2 ^ 63 = 2 ^ (63 - k) * 2 ^ k := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
        have heven : 2 ^ (63 - k) % 2 = 0 := by
          have : 63 - k = (63 - k - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; omega
        omega
      simp only [Nat.testBit_eq_decide_div_mod_eq, haddb]
    · by_cases hk63 : k = 63
      · subst hk63
        simp only [decide_true, Bool.xor_true, hbit]
        have h1 : decide (2 ^ 63 ≤ a.toNat) = false := decide_eq_false (by omega)
        have h2 : (a.toNat + 2 ^ 63).testBit 63 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        rw [h1, h2]; rfl
      · have hne : decide (63 = k) = false := decide_eq_false (by omega)
        rw [hne, Bool.xor_false]
        have hbig : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have h1 : a.toNat.testBit k = false := Nat.testBit_lt_two_pow (by omega)
        have h2 : (a.toNat + 2 ^ 63).testBit k = false := Nat.testBit_lt_two_pow (by omega)
        rw [h1, h2]
  · simp only [h, ↓reduceIte]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hk : k < 63
    · have hne : decide (63 = k) = false := decide_eq_false (by omega)
      rw [hne, Bool.xor_false]
      have hsub : a.toNat = (a.toNat - 2 ^ 63) + 2 ^ 63 := by omega
      have hpow : 2 ^ 63 = 2 ^ (63 - k) * 2 ^ k := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have hdiv : a.toNat / 2 ^ k % 2 = (a.toNat - 2 ^ 63) / 2 ^ k % 2 := by
        have h1 : ((a.toNat - 2 ^ 63) + 2 ^ (63 - k) * 2 ^ k) / 2 ^ k = (a.toNat - 2 ^ 63) / 2 ^ k + 2 ^ (63 - k) :=
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)
        have h2 : a.toNat / 2 ^ k = (a.toNat - 2 ^ 63) / 2 ^ k + 2 ^ (63 - k) := by
          rw [← h1, ← hpow, ← hsub]
        have heven : 2 ^ (63 - k) % 2 = 0 := by
          have : 63 - k = (63 - k - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; omega
        omega
      simp only [Nat.testBit_eq_decide_div_mod_eq, hdiv]
    · by_cases hk63 : k = 63
      · subst hk63
        simp only [decide_true, Bool.xor_true, hbit]
        have h1 : decide (2 ^ 63 ≤ a.toNat) = true := decide_eq_true (by omega)
        have h2 : (a.toNat - 2 ^ 63).testBit 63 = false := Nat.testBit_lt_two_pow (by omega)
        rw [h1, h2]; rfl
      · have hne : decide (63 = k) = false := decide_eq_false (by omega)
        rw [hne, Bool.xor_false]
        have hbig : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have h1 : a.toNat.testBit k = false := Nat.testBit_lt_two_pow (by omega)
        have h2 : (a.toNat - 2 ^ 63).testBit k = false := Nat.testBit_lt_two_pow (by omega)
        rw [h1, h2]

private theorem slt_xor_pow_iff (k a b : Nat) (ha : a < 2 ^ (k + 1)) (hb : b < 2 ^ (k + 1)) :
    let H := 2 ^ k
    let W := 2 ^ (k + 1)
    let fa := if a < H then a + H else a - H
    let fb := if b < H then b + H else b - H
    decide ((if 2 * fa < W then (fa : Int) else (fa : Int) - (W : Int)) <
            (if 2 * fb < W then (fb : Int) else (fb : Int) - (W : Int))) =
      decide (a < b) := by
  intro H W fa fb
  have hW : W = 2 * H := by dsimp [H, W]; rw [Nat.pow_succ]; omega
  rw [hW]
  have ha' : a < 2 * H := hW ▸ ha
  have hb' : b < 2 * H := hW ▸ hb
  by_cases haH : a < H <;> by_cases hbH : b < H <;>
    simp only [fa, fb, haH, hbH, ↓reduceIte]
  · have h1 : ¬(2 * (a + H) < 2 * H) := by omega
    have h2 : ¬(2 * (b + H) < 2 * H) := by omega
    simp only [h1, h2, ↓reduceIte]
    cases hlt : decide (a < b)
    · have hf : ¬(a < b) := by simpa using hlt
      exact decide_eq_false (by omega)
    · have ht : a < b := by simpa using hlt
      exact decide_eq_true (by omega)
  · have h1 : ¬(2 * (a + H) < 2 * H) := by omega
    have h2 : 2 * (b - H) < 2 * H := by omega
    simp only [h1, h2, ↓reduceIte]
    rw [decide_eq_true (by omega), decide_eq_true (by omega)]
  · have h1 : 2 * (a - H) < 2 * H := by omega
    have h2 : ¬(2 * (b + H) < 2 * H) := by omega
    simp only [h1, h2, ↓reduceIte]
    rw [decide_eq_false (by omega), decide_eq_false (by omega)]
  · have h1 : 2 * (a - H) < 2 * H := by omega
    have h2 : 2 * (b - H) < 2 * H := by omega
    simp only [h1, h2, ↓reduceIte]
    cases hlt : decide (a < b)
    · have hf : ¬(a < b) := by simpa using hlt
      exact decide_eq_false (by omega)
    · have ht : a < b := by simpa using hlt
      exact decide_eq_true (by omega)

/-- Model of `tck/sim_x64.taut::x64sim_u64_lt`: XOR sign-bit flip reduces unsigned `<u` to signed `<s`! -/
theorem tck_x64_u64_lt_xor_sign_iff (a b : BitVec 64) :
    BitVec.slt (a ^^^ 0x8000000000000000#64) (b ^^^ 0x8000000000000000#64) = BitVec.ult a b := by
  simp only [BitVec.slt, BitVec.ult, BitVec.toInt, bv64_xor_sign_toNat]
  exact slt_xor_pow_iff 63 a.toNat b.toNat a.isLt b.isLt

/-- Model of `tck/sim_x86_32.taut::x86sim_eval_cc` condition-code complementarity. -/
def x86EvalCc (cc : Nat) (zf sf of cf pf : Bool) : Bool :=
  match cc % 16 with
  | 0 => of | 1 => !of
  | 2 => cf | 3 => !cf
  | 4 => zf | 5 => !zf
  | 6 => cf || zf | 7 => !cf && !zf
  | 8 => sf | 9 => !sf
  | 10 => pf | 11 => !pf
  | 12 => sf != of | 13 => sf == of
  | 14 => zf || (sf != of) | _ => !zf && (sf == of)

theorem tck_x86_cc_pair_complement_0_1 (zf sf of cf pf : Bool) :
    x86EvalCc 1 zf sf of cf pf = !x86EvalCc 0 zf sf of cf pf := by cases of <;> rfl
theorem tck_x86_cc_pair_complement_2_3 (zf sf of cf pf : Bool) :
    x86EvalCc 3 zf sf of cf pf = !x86EvalCc 2 zf sf of cf pf := by cases cf <;> rfl
theorem tck_x86_cc_pair_complement_4_5 (zf sf of cf pf : Bool) :
    x86EvalCc 5 zf sf of cf pf = !x86EvalCc 4 zf sf of cf pf := by cases zf <;> rfl
theorem tck_x86_cc_pair_complement_6_7 (zf sf of cf pf : Bool) :
    x86EvalCc 7 zf sf of cf pf = !x86EvalCc 6 zf sf of cf pf := by cases cf <;> cases zf <;> rfl
theorem tck_x86_cc_pair_complement_8_9 (zf sf of cf pf : Bool) :
    x86EvalCc 9 zf sf of cf pf = !x86EvalCc 8 zf sf of cf pf := by cases sf <;> rfl
theorem tck_x86_cc_pair_complement_10_11 (zf sf of cf pf : Bool) :
    x86EvalCc 11 zf sf of cf pf = !x86EvalCc 10 zf sf of cf pf := by cases pf <;> rfl
theorem tck_x86_cc_pair_complement_12_13 (zf sf of cf pf : Bool) :
    x86EvalCc 13 zf sf of cf pf = !x86EvalCc 12 zf sf of cf pf := by cases sf <;> cases of <;> rfl
theorem tck_x86_cc_pair_complement_14_15 (zf sf of cf pf : Bool) :
    x86EvalCc 15 zf sf of cf pf = !x86EvalCc 14 zf sf of cf pf := by
  cases zf <;> cases sf <;> cases of <;> rfl

theorem tck_x86_cc_all_16_xor1_complement (cc : Nat) (hcc : cc < 16) (zf sf of cf pf : Bool) :
    x86EvalCc (cc ^^^ 1) zf sf of cf pf = !x86EvalCc cc zf sf of cf pf := by
  revert cc hcc
  refine nat_lt16_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (cases zf <;> cases sf <;> cases of <;> cases cf <;> cases pf <;> rfl)

/-- Model of `tck/sim_x86_32_sse2.taut::x86sim_pack4x32` and `x86sim_lane32`. -/
def pack4x32Lo (l0 l1 : BitVec 64) : BitVec 64 :=
  (l0 &&& 0xffffffff#64) ||| ((l1 &&& 0xffffffff#64) <<< 32)

def pack4x32Hi (l2 l3 : BitVec 64) : BitVec 64 :=
  (l2 &&& 0xffffffff#64) ||| ((l3 &&& 0xffffffff#64) <<< 32)

def lane32 (lo hi : BitVec 64) (lane : Nat) : BitVec 64 :=
  match lane % 4 with
  | 0 => lo &&& 0xffffffff#64
  | 1 => (lo >>> 32) &&& 0xffffffff#64
  | 2 => hi &&& 0xffffffff#64
  | _ => (hi >>> 32) &&& 0xffffffff#64

private theorem mask32_64_getElem (i : Nat) (hi : i < 64) :
    (0xffffffff#64)[i] = decide (i < 32) := by
  rw [BitVec.getElem_eq_testBit_toNat]
  change (2 ^ 32 - 1).testBit i = decide (i < 32)
  exact Nat.testBit_two_pow_sub_one 32 i

theorem tck_sse2_pack_lane0_roundtrip (l0 l1 l2 l3 : BitVec 64) :
    lane32 (pack4x32Lo l0 l1) (pack4x32Hi l2 l3) 0 = (l0 &&& 0xffffffff#64) := by
  ext i hi; unfold lane32 pack4x32Lo
  simp only [Nat.zero_mod, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft,
    mask32_64_getElem i hi]
  by_cases h32 : i < 32 <;> simp [h32]

theorem tck_sse2_pack_lane1_roundtrip (l0 l1 l2 l3 : BitVec 64) :
    lane32 (pack4x32Lo l0 l1) (pack4x32Hi l2 l3) 1 = (l1 &&& 0xffffffff#64) := by
  ext i hi; unfold lane32 pack4x32Lo
  simp only [Nat.one_mod, BitVec.getElem_and, BitVec.getElem_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, mask32_64_getElem i hi]
  by_cases h32 : i < 32
  · have hlt64 : 32 + i < 64 := by omega
    have hm2 : (0xffffffff#64)[32 + i] = false := by
      rw [mask32_64_getElem _ hlt64]; exact decide_eq_false (by omega)
    have hnot : ¬(32 + i < 32) := by omega
    simp [h32, hlt64, hm2, hnot, Nat.add_sub_cancel_left,
      BitVec.getLsbD_eq_getElem hi, mask32_64_getElem i hi]
  · simp [h32]

theorem tck_sse2_pack_lane2_roundtrip (l0 l1 l2 l3 : BitVec 64) :
    lane32 (pack4x32Lo l0 l1) (pack4x32Hi l2 l3) 2 = (l2 &&& 0xffffffff#64) := by
  have h := tck_sse2_pack_lane0_roundtrip l2 l3 l0 l1
  simpa [lane32, pack4x32Lo, pack4x32Hi] using h

theorem tck_sse2_pack_lane3_roundtrip (l0 l1 l2 l3 : BitVec 64) :
    lane32 (pack4x32Lo l0 l1) (pack4x32Hi l2 l3) 3 = (l3 &&& 0xffffffff#64) := by
  have h := tck_sse2_pack_lane1_roundtrip l2 l3 l0 l1
  simpa [lane32, pack4x32Lo, pack4x32Hi] using h

theorem tck_sse2_repack_identity (lo hi : BitVec 64) :
    pack4x32Lo (lane32 lo hi 0) (lane32 lo hi 1) = lo ∧
    pack4x32Hi (lane32 lo hi 2) (lane32 lo hi 3) = hi := by
  constructor
  · ext i hlt
    unfold pack4x32Lo lane32
    simp only [Nat.zero_mod, Nat.one_mod, BitVec.getElem_or, BitVec.getElem_and,
      BitVec.getElem_shiftLeft, mask32_64_getElem i hlt]
    by_cases h32 : i < 32
    · simp [h32]
    · have hsub : i - 32 < 64 := by omega
      have h32s : i - 32 < 32 := by omega
      have hadd : 32 + (i - 32) = i := by omega
      simp only [h32, decide_false, Bool.and_false, Bool.false_or, Bool.not_false, Bool.true_and,
        BitVec.getElem_ushiftRight, mask32_64_getElem (i - 32) hsub,
        h32s, decide_true, Bool.and_true, hadd, BitVec.getLsbD_eq_getElem hlt]
  · ext i hlt
    unfold pack4x32Hi lane32
    simp only [BitVec.getElem_or, BitVec.getElem_and,
      BitVec.getElem_shiftLeft, mask32_64_getElem i hlt]
    by_cases h32 : i < 32
    · simp [h32]
    · have hsub : i - 32 < 64 := by omega
      have h32s : i - 32 < 32 := by omega
      have hadd : 32 + (i - 32) = i := by omega
      simp only [h32, decide_false, Bool.and_false, Bool.false_or, Bool.not_false, Bool.true_and,
        BitVec.getElem_ushiftRight, mask32_64_getElem (i - 32) hsub,
        h32s, decide_true, Bool.and_true, hadd, BitVec.getLsbD_eq_getElem hlt]

/-- Simulator RAM bounds safety (`tck/sim_rv32.taut`, `sim_xtensa.taut`, `sim_x64.taut`, `sim_x86_32.taut`). -/
def simRamAccessSafe (ramLen a width : Int) : Bool :=
  decide (0 ≤ a ∧ 0 < width ∧ width ≤ 65536 ∧ ramLen ≥ 65536 ∧ a ≤ 65536 - width)

theorem tck_ram_access_in_bounds (ramLen a w k : Int)
    (hsafe : simRamAccessSafe ramLen a w = true) (hk0 : 0 ≤ k) (hkw : k < w) :
    0 ≤ a + k ∧ a + k < ramLen := by
  unfold simRamAccessSafe at hsafe
  simp only [decide_eq_true_eq] at hsafe
  omega

theorem tck_ram_access_neg_short_ram (ramLen a w : Int) (h : ramLen < 65536) :
    simRamAccessSafe ramLen a w = false := by
  unfold simRamAccessSafe; simp; omega

theorem tck_ram_access_neg_past_top (ramLen a w : Int) (h : a > 65536 - w) :
    simRamAccessSafe ramLen a w = false := by
  unfold simRamAccessSafe; simp; omega

theorem tck_ram_access_neg_negative_addr (ramLen a w : Int) (h : a < 0) :
    simRamAccessSafe ramLen a w = false := by
  unfold simRamAccessSafe; simp; omega

theorem tck_rv32_ret_count_bounds (ri retCount : Nat) (h : ri < retCount ∧ ri < 22) :
    10 + ri < 32 := by omega

theorem tck_xtensa_phys_reg_mod64 (wb r : Nat) : (wb + r) % 64 < 64 := Nat.mod_lt _ (by omega)

theorem tck_x64_rex_reg_bounds (modrm rexB : Nat) :
    ((modrm % 8) ||| ((rexB % 2) <<< 3)) < 16 := by
  have h1 : modrm % 8 < 8 := Nat.mod_lt _ (by omega)
  have h2 : rexB % 2 < 2 := Nat.mod_lt _ (by omega)
  generalize modrm % 8 = a at h1 ⊢
  generalize rexB % 2 = b at h2 ⊢
  revert b h2; refine nat_lt2_all ?_ ?_ <;> (revert a h1; refine nat_lt8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide)

/-- Model of `libkova` 4-slot C-ABI output-pointer aliasing guard (`libkova.taut`, `libkova_direct_exe.taut`). -/
def cabiSlotsAliased (pOut pLen pEp pEl : Nat) : Bool :=
  (pOut != 0 && pOut == pLen) ||
  (pEp != 0 && (pEp == pOut || pEp == pLen || pEp == pEl)) ||
  (pEl != 0 && (pEl == pOut || pEl == pLen))

theorem libkova_cabi_no_alias_out_len_disjoint (pOut pLen pEp pEl : Nat)
    (hOk : cabiSlotsAliased pOut pLen pEp pEl = false) (hOut : pOut ≠ 0) :
    pOut ≠ pLen := by
  intro heq; subst heq
  unfold cabiSlotsAliased at hOk
  simp [hOut] at hOk

theorem libkova_cabi_no_alias_ep_disjoint_all (pOut pLen pEp pEl : Nat)
    (hOk : cabiSlotsAliased pOut pLen pEp pEl = false) (hEp : pEp ≠ 0) :
    pEp ≠ pOut ∧ pEp ≠ pLen ∧ pEp ≠ pEl := by
  unfold cabiSlotsAliased at hOk
  refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp [hEp] at hOk

theorem libkova_cabi_no_alias_el_disjoint_out_len (pOut pLen pEp pEl : Nat)
    (hOk : cabiSlotsAliased pOut pLen pEp pEl = false) (hEl : pEl ≠ 0) :
    pEl ≠ pOut ∧ pEl ≠ pLen := by
  unfold cabiSlotsAliased at hOk
  refine ⟨?_, ?_⟩ <;> intro heq <;> subst heq <;> simp [hEl] at hOk

theorem libkova_cabi_neg_out_eq_len_rejected (p pEp pEl : Nat) (hp : p ≠ 0) :
    cabiSlotsAliased p p pEp pEl = true := by
  unfold cabiSlotsAliased; simp [hp]

theorem libkova_cabi_neg_ep_eq_out_rejected (p pLen pEl : Nat) (hp : p ≠ 0) :
    cabiSlotsAliased p pLen p pEl = true := by
  unfold cabiSlotsAliased; simp [hp]

theorem libkova_cabi_neg_ep_eq_el_rejected (pOut pLen p : Nat) (hp : p ≠ 0) :
    cabiSlotsAliased pOut pLen p p = true := by
  unfold cabiSlotsAliased; simp [hp]

theorem libkova_cabi_neg_el_eq_len_rejected (pOut p pEp : Nat) (hp : p ≠ 0) :
    cabiSlotsAliased pOut p pEp p = true := by
  unfold cabiSlotsAliased; simp [hp]

theorem libkova_cabi_null_err_slots_allowed (pOut pLen : Nat) (hneq : pOut ≠ pLen) :
    cabiSlotsAliased pOut pLen 0 0 = false := by
  unfold cabiSlotsAliased; simp [hneq]

theorem libkova_cabi_all_four_distinct_accepted (a b c d : Nat)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    cabiSlotsAliased a b c d = false := by
  unfold cabiSlotsAliased
  simp [hab, hcd, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd]

/-- Model of `libkova` `KJIT` v1 binary metadata table layout (`libkova/libkova.taut::build_kjit_v1_metadata`). -/
def kjitTotalSize (nFn nRel strtabLen : Nat) : Nat := 20 + nFn * 16 + nRel * 24 + strtabLen
def kjitFuncsStart : Nat := 20
def kjitRelocsStart (nFn : Nat) : Nat := 20 + nFn * 16
def kjitStrtabStart (nFn nRel : Nat) : Nat := 20 + nFn * 16 + nRel * 24

theorem libkova_kjit_header_at_least_20 (nf nr st : Nat) : 20 ≤ kjitTotalSize nf nr st := by
  unfold kjitTotalSize; omega

theorem libkova_kjit_sections_ordered (nf nr st : Nat) :
    kjitFuncsStart ≤ kjitRelocsStart nf ∧
    kjitRelocsStart nf ≤ kjitStrtabStart nf nr ∧
    kjitStrtabStart nf nr ≤ kjitTotalSize nf nr st := by
  unfold kjitFuncsStart kjitRelocsStart kjitStrtabStart kjitTotalSize; omega

theorem libkova_kjit_fn_rec_in_bounds (nf nr st i : Nat) (hi : i < nf) :
    kjitFuncsStart + i * 16 + 16 ≤ kjitRelocsStart nf ∧
    kjitFuncsStart + i * 16 + 16 ≤ kjitTotalSize nf nr st := by
  unfold kjitFuncsStart kjitRelocsStart kjitTotalSize; omega

theorem libkova_kjit_reloc_rec_in_bounds (nf nr st j : Nat) (hj : j < nr) :
    kjitRelocsStart nf + j * 24 + 24 ≤ kjitStrtabStart nf nr ∧
    kjitRelocsStart nf + j * 24 + 24 ≤ kjitTotalSize nf nr st := by
  unfold kjitRelocsStart kjitStrtabStart kjitTotalSize; omega

theorem libkova_kjit_strtab_in_bounds (nf nr st off len : Nat) (h : off + len ≤ st) :
    kjitStrtabStart nf nr + off + len ≤ kjitTotalSize nf nr st := by
  unfold kjitStrtabStart kjitTotalSize; omega

theorem libkova_kjit_code_size_nonneg (coff nextOff : Nat) :
    (if nextOff > coff then nextOff - coff else 0) + coff = max nextOff coff := by
  split <;> omega

/-- Model of `libkova_direct_exe.taut::kova_build_direct_exe_mem` 6-bit flag decoding orthogonality. -/
def directExeFlagBit (flags : BitVec 32) (bit : Nat) : Bool := (flags &&& (1#32 <<< bit)) != 0#32

theorem libkova_direct_exe_flags_orthogonal (f : BitVec 32) (b1 b2 : Nat)
    (hb1 : b1 < 6) (hb2 : b2 < 6) (hne : b1 ≠ b2) :
    directExeFlagBit (f ^^^ (1#32 <<< b1)) b2 = directExeFlagBit f b2 := by
  unfold directExeFlagBit
  have h1_lt : ∀ k : Nat, k < 32 → k ≥ 1 → (1#32).getLsbD k = false := by
    intro k hk hge
    rw [BitVec.getLsbD_eq_getElem hk]
    exact bv32_bit_false_of_lt (k := 1) (by decide) hk hge
  have heq : ((f ^^^ (1#32 <<< b1)) &&& (1#32 <<< b2)) = (f &&& (1#32 <<< b2)) := by
    apply bv32_ext_all
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    by_cases h2 : i = b2
    · subst h2
      have hzero : (1#32 <<< b1).getLsbD i = false := by
        rw [BitVec.getLsbD_shiftLeft]
        by_cases hge : b1 ≤ i
        · have h1 := h1_lt (i - b1) (by omega) (by omega)
          simp [h1]
        · simp [hge]
      rw [hzero, Bool.xor_false]
    · have hzero2 : (1#32 <<< b2).getLsbD i = false := by
        rw [BitVec.getLsbD_shiftLeft]
        by_cases hge : b2 ≤ i
        · have h1 := h1_lt (i - b2) (by omega) (by omega)
          simp [h1]
        · simp [hge]
      rw [hzero2, Bool.and_false, Bool.and_false]
  rw [heq]

theorem libkova_direct_exe_flags_toggle_flips (f : BitVec 32) (b : Nat) (hb : b < 6) :
    directExeFlagBit (f ^^^ (1#32 <<< b)) b = !directExeFlagBit f b := by
  unfold directExeFlagBit
  have hb32 : b < 32 := by omega
  have hbit_self : (1#32 <<< b).getLsbD b = true := by
    rw [BitVec.getLsbD_shiftLeft]; simp [hb32]
  have hbit_other : ∀ i, i < 32 → i ≠ b → (1#32 <<< b).getLsbD i = false := by
    intro i hi hne
    rw [BitVec.getLsbD_shiftLeft]
    by_cases hge : b ≤ i
    · have h1 : (1#32).getLsbD (i - b) = false := by
        rw [BitVec.getLsbD_eq_getElem (by omega)]
        exact bv32_bit_false_of_lt (k := 1) (by decide) (by omega) (by omega)
      simp [h1]
    · simp [hge]
  have h1 : ∀ x : BitVec 32, ((x &&& (1#32 <<< b)) != 0#32) = x.getLsbD b := by
    intro x
    cases hx : x.getLsbD b
    · have hz : (x &&& (1#32 <<< b)) = 0#32 := by
        apply bv32_ext_all; intro i hi
        rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
        by_cases hib : i = b
        · subst hib; simp [hx]
        · simp [hbit_other i hi hib]
      simp [hz]
    · have hnz : (x &&& (1#32 <<< b)) ≠ 0#32 := by
        intro h0
        have hb0 := congrArg (fun v => v.getLsbD b) h0
        rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, hx, hbit_self] at hb0
        exact absurd hb0 (by decide)
      simp [hnz]
  rw [h1, h1, BitVec.getLsbD_xor, hbit_self, Bool.xor_true]

-- =========================================================================
-- Chapter 5: Extended Structural & Algebraic Invariants Across All 7 Packages
-- =========================================================================

/-- `verify/cert/bv_fp_core.taut`: IEEE-754 sign/exponent/fraction decompositions & predicates. -/
def f32SignBit (x : BitVec 32) : Bool := x[31]
def f32Neg (x : BitVec 32) : BitVec 32 := x ^^^ 0x80000000#32
def f32Abs (x : BitVec 32) : BitVec 32 := x &&& 0x7fffffff#32
def f32Copysign (mag sgn : BitVec 32) : BitVec 32 := (mag &&& 0x7fffffff#32) ||| (sgn &&& 0x80000000#32)

theorem bv_fp_fneg_flips_sign (x : BitVec 32) : f32SignBit (f32Neg x) = !f32SignBit x := by
  unfold f32SignBit f32Neg; simp

theorem bv_fp_fabs_clears_sign (x : BitVec 32) : f32SignBit (f32Abs x) = false := by
  unfold f32SignBit f32Abs; simp

theorem bv_fp_fabs_neg_invariance (x : BitVec 32) : f32Abs (f32Neg x) = f32Abs x := by
  apply bv32_ext_all
  refine nat_lt32_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (unfold f32Abs f32Neg; simp)

theorem bv_fp_copysign_sign_exact (m s : BitVec 32) : f32SignBit (f32Copysign m s) = f32SignBit s := by
  unfold f32SignBit f32Copysign; simp

theorem bv_fp_copysign_mag_exact (m s : BitVec 32) : f32Abs (f32Copysign m s) = f32Abs m := by
  apply bv32_ext_all
  refine nat_lt32_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (unfold f32Abs f32Copysign; simp)

theorem bv_fp_copysign_neg_self (x : BitVec 32) : f32Copysign x (f32Neg x) = f32Neg x := by
  apply bv32_ext_all
  refine nat_lt32_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (unfold f32Copysign f32Neg; simp)

theorem bv_fp_copysign_abs_is_abs (x : BitVec 32) : f32Copysign x (f32Abs x) = f32Abs x := by
  apply bv32_ext_all
  refine nat_lt32_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (unfold f32Copysign f32Abs; simp)

theorem bv_fp_copysign_compose (m s1 s2 : BitVec 32) :
    f32Copysign (f32Copysign m s1) s2 = f32Copysign m s2 := by
  apply bv32_ext_all
  refine nat_lt32_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (unfold f32Copysign; simp)

def f64SignBit (x : BitVec 64) : Bool := x[63]
def f64Neg (x : BitVec 64) : BitVec 64 := x ^^^ 0x8000000000000000#64
def f64Abs (x : BitVec 64) : BitVec 64 := x &&& 0x7fffffffffffffff#64
def f64Copysign (mag sgn : BitVec 64) : BitVec 64 :=
  (mag &&& 0x7fffffffffffffff#64) ||| (sgn &&& 0x8000000000000000#64)

theorem bv_fp64_fneg_flips_sign (x : BitVec 64) : f64SignBit (f64Neg x) = !f64SignBit x := by
  unfold f64SignBit f64Neg; simp

theorem bv_fp64_fabs_clears_sign (x : BitVec 64) : f64SignBit (f64Abs x) = false := by
  unfold f64SignBit f64Abs; simp

theorem bv_fp64_fabs_neg_invariance (x : BitVec 64) : f64Abs (f64Neg x) = f64Abs x := by
  ext i hi; unfold f64Abs f64Neg
  simp only [BitVec.getElem_and, BitVec.getElem_xor]
  by_cases h63 : i = 63
  · subst h63; simp
  · have h1 : (0x7fffffffffffffff#64)[i] = true := by
      rw [BitVec.getElem_eq_testBit_toNat]; change (2 ^ 63 - 1).testBit i = true
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
    have h2 : (0x8000000000000000#64)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]; change (2 ^ 63).testBit i = false
      rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
    simp [h1, h2]

theorem bv_fp64_copysign_sign_exact (m s : BitVec 64) : f64SignBit (f64Copysign m s) = f64SignBit s := by
  unfold f64SignBit f64Copysign; simp

theorem bv_fp64_copysign_mag_exact (m s : BitVec 64) : f64Abs (f64Copysign m s) = f64Abs m := by
  ext i hi; unfold f64Abs f64Copysign
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  by_cases h63 : i = 63
  · subst h63; simp
  · have h1 : (0x7fffffffffffffff#64)[i] = true := by
      rw [BitVec.getElem_eq_testBit_toNat]; change (2 ^ 63 - 1).testBit i = true
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
    have h2 : (0x8000000000000000#64)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]; change (2 ^ 63).testBit i = false
      rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
    simp [h1, h2]

theorem bv_fp64_copysign_compose (m s1 s2 : BitVec 64) :
    f64Copysign (f64Copysign m s1) s2 = f64Copysign m s2 := by
  ext i hi; unfold f64Copysign
  simp only [BitVec.getElem_or, BitVec.getElem_and]
  by_cases h63 : i = 63
  · subst h63; simp
  · have h1 : (0x7fffffffffffffff#64)[i] = true := by
      rw [BitVec.getElem_eq_testBit_toNat]; change (2 ^ 63 - 1).testBit i = true
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
    have h2 : (0x8000000000000000#64)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]; change (2 ^ 63).testBit i = false
      rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
    simp [h1, h2]

/-- `verify/cert/bv_builder.taut`: 32-bit and 64-bit `SUBS`/`ADDS` unsigned carry & zero flag exactness. -/
theorem bv32_sub_zero_iff_eq (a b : BitVec 32) : (a - b = 0#32) ↔ a = b := by
  constructor
  · intro h
    have h1 : (a - b).toNat = (0#32).toNat := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub, BitVec.toNat_zero] at h1
    have ha := a.isLt; have hb := b.isLt
    exact BitVec.eq_of_toNat_eq (by omega)
  · intro h; subst h; simp

theorem bv64_sub_zero_iff_eq (a b : BitVec 64) : (a - b = 0#64) ↔ a = b := by
  constructor
  · intro h
    have h1 : (a - b).toNat = (0#64).toNat := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub, BitVec.toNat_zero] at h1
    have ha := a.isLt; have hb := b.isLt
    exact BitVec.eq_of_toNat_eq (by omega)
  · intro h; subst h; simp

theorem bv32_add_sub_cancel (a b : BitVec 32) : (a + b) - b = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add]
  have ha := a.isLt; have hb := b.isLt; omega

theorem bv64_add_sub_cancel (a b : BitVec 64) : (a + b) - b = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add]
  have ha := a.isLt; have hb := b.isLt; omega

theorem bv32_sub_add_cancel (a b : BitVec 32) : (a - b) + b = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub]
  have ha := a.isLt; have hb := b.isLt; omega

theorem bv64_sub_add_cancel (a b : BitVec 64) : (a - b) + b = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub]
  have ha := a.isLt; have hb := b.isLt; omega

theorem bv32_add_comm_eq (a b : BitVec 32) : a + b = b + a := BitVec.add_comm a b
theorem bv64_add_comm_eq (a b : BitVec 64) : a + b = b + a := BitVec.add_comm a b

theorem bv32_not_add_one_eq_neg (x : BitVec 32) : ~~~x + 1#32 = -x := by
  rw [BitVec.neg_eq_not_add]

theorem bv64_not_add_one_eq_neg (x : BitVec 64) : ~~~x + 1#64 = -x := by
  rw [BitVec.neg_eq_not_add]

theorem bv32_sub_eq_add_not_add_one (a b : BitVec 32) : a - b = a + ~~~b + 1#32 := by
  rw [BitVec.sub_eq_add_neg, ← bv32_not_add_one_eq_neg, BitVec.add_assoc]

theorem bv64_sub_eq_add_not_add_one (a b : BitVec 64) : a - b = a + ~~~b + 1#64 := by
  rw [BitVec.sub_eq_add_neg, ← bv64_not_add_one_eq_neg, BitVec.add_assoc]

/-- `verify/pins.taut` & `verify/reentrancy_audit.taut`: bounded byte-slice safety (`mc_bytes_slice`). -/
def clampSliceLo (lo n : Int) : Int := if lo < 0 then 0 else if lo > n then n else lo
def clampSliceHi (lo hi n : Int) : Int :=
  let s := clampSliceLo lo n
  if hi < s then s else if hi > n then n else hi

theorem slice_clamp_bounds (lo hi n : Int) (hn : 0 ≤ n) :
    0 ≤ clampSliceLo lo n ∧
    clampSliceLo lo n ≤ clampSliceHi lo hi n ∧
    clampSliceHi lo hi n ≤ n := by
  unfold clampSliceHi clampSliceLo
  by_cases h1 : lo < 0 <;> by_cases h2 : lo > n <;> simp only [h1, h2, ↓reduceIte]
  all_goals (split <;> (try split) <;> omega)

theorem slice_clamp_len_nonneg (lo hi n : Int) (hn : 0 ≤ n) :
    0 ≤ clampSliceHi lo hi n - clampSliceLo lo n := by
  have h := slice_clamp_bounds lo hi n hn; omega

theorem slice_clamp_len_le_n (lo hi n : Int) (hn : 0 ≤ n) :
    clampSliceHi lo hi n - clampSliceLo lo n ≤ n := by
  have h := slice_clamp_bounds lo hi n hn; omega

theorem slice_clamp_empty_when_hi_le_lo (lo hi n : Int) (hn : 0 ≤ n) (h : hi ≤ lo) :
    clampSliceHi lo hi n = clampSliceLo lo n := by
  unfold clampSliceHi clampSliceLo
  by_cases h1 : lo < 0 <;> by_cases h2 : lo > n <;> simp only [h1, h2, ↓reduceIte]
  all_goals (split <;> (try split) <;> omega)

theorem slice_clamp_exact_in_bounds (lo hi n : Int) (h0 : 0 ≤ lo) (hlh : lo ≤ hi) (hn : hi ≤ n) :
    clampSliceLo lo n = lo ∧ clampSliceHi lo hi n = hi := by
  unfold clampSliceHi clampSliceLo
  have h1 : ¬(lo < 0) := by omega
  have h2 : ¬(lo > n) := by omega
  have h3 : ¬(hi < lo) := by omega
  have h4 : ¬(hi > n) := by omega
  simp [h1, h2, h3, h4]

/-- `verify/checker.taut`: 3-tier verification mode monotonicity (`off` < `bugfind` < `strict`). -/
def checkModeRunsDataflow (mode : Nat) : Bool := decide (mode ≥ 1)
def checkModeFailsOnUnproved (mode : Nat) : Bool := decide (mode ≥ 2)

theorem checker_off_no_dataflow : checkModeRunsDataflow 0 = false ∧ checkModeFailsOnUnproved 0 = false := by
  decide

theorem checker_bugfind_runs_dataflow_only :
    checkModeRunsDataflow 1 = true ∧ checkModeFailsOnUnproved 1 = false := by decide

theorem checker_strict_runs_both :
    checkModeRunsDataflow 2 = true ∧ checkModeFailsOnUnproved 2 = true := by decide

theorem checker_fail_unproved_implies_dataflow (m : Nat)
    (h : checkModeFailsOnUnproved m = true) : checkModeRunsDataflow m = true := by
  unfold checkModeFailsOnUnproved at h
  unfold checkModeRunsDataflow
  simp only [decide_eq_true_eq] at h ⊢; omega

/-- `verify/cert/bv_typed_mem.taut`: KIR type width & FP/scalar classification invariants. -/
def kirTyBitWidth (ty ptrBits : Nat) : Nat :=
  match ty with
  | 1 => 1 | 2 => 8 | 3 => 16 | 4 => 32 | 5 => 64
  | 6 => 32 | 7 => 64 | 8 => ptrBits | _ => 0

theorem kir_ty_width_int_exact (pb : Nat) :
    kirTyBitWidth 1 pb = 1 ∧ kirTyBitWidth 2 pb = 8 ∧
    kirTyBitWidth 3 pb = 16 ∧ kirTyBitWidth 4 pb = 32 ∧ kirTyBitWidth 5 pb = 64 := by
  simp [kirTyBitWidth]

theorem kir_ty_width_fp_exact (pb : Nat) :
    kirTyBitWidth 6 pb = 32 ∧ kirTyBitWidth 7 pb = 64 := by
  simp [kirTyBitWidth]

theorem kir_ty_width_ptr_exact (pb : Nat) : kirTyBitWidth 8 pb = pb := rfl

theorem kir_ty_width_bounded (ty pb : Nat) (hpb : pb = 32 ∨ pb = 64) :
    kirTyBitWidth ty pb ≤ 64 := by
  unfold kirTyBitWidth; split <;> omega

/-- `verify/cert/bv_fp_core.taut`: dynamic pointer root merge semilattice (`ext_merge_dyn_root`). -/
def mergeDynRoot (a b : Int) : Int := if a = b then a else -1

theorem dyn_root_merge_idempotent (a : Int) : mergeDynRoot a a = a := by simp [mergeDynRoot]

theorem dyn_root_merge_comm (a b : Int) : mergeDynRoot a b = mergeDynRoot b a := by
  unfold mergeDynRoot
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := Ne.symm h
    simp [h, h']

theorem dyn_root_merge_bottom_left (b : Int) : mergeDynRoot (-1) b = -1 := by
  unfold mergeDynRoot; split <;> omega

theorem dyn_root_merge_bottom_right (a : Int) : mergeDynRoot a (-1) = -1 := by
  unfold mergeDynRoot; split <;> omega

theorem dyn_root_merge_assoc (a b c : Int) :
    mergeDynRoot (mergeDynRoot a b) c = mergeDynRoot a (mergeDynRoot b c) := by
  unfold mergeDynRoot
  by_cases hab : a = b <;> by_cases hbc : b = c <;> simp_all

theorem dyn_root_merge_nonneg_implies_eq (a b : Int) (h : 0 ≤ mergeDynRoot a b) :
    a = b ∧ 0 ≤ a := by
  unfold mergeDynRoot at h
  split at h
  · exact ⟨‹_›, h⟩
  · omega

/-- `backend/pipeline/par_opt.taut` & `backend/verify/par_verify.taut`: LPT worker count clamping. -/
def resolveWorkerCount (hw requested cap nFuncs : Nat) : Nat :=
  let effReq := if requested = 0 then hw else min requested hw
  let bounded := min effReq cap
  let byFns := min bounded nFuncs
  if byFns < 1 then 1 else byFns

theorem par_worker_count_ge_one (hw req cap nf : Nat) :
    1 ≤ resolveWorkerCount hw req cap nf := by
  unfold resolveWorkerCount; dsimp; by_cases h1 : req = 0 <;> simp only [h1, ↓reduceIte] <;> split <;> omega

theorem par_worker_count_le_cap (hw req cap nf : Nat) (hcap : 1 ≤ cap) :
    resolveWorkerCount hw req cap nf ≤ cap := by
  unfold resolveWorkerCount; dsimp; by_cases h1 : req = 0 <;> simp only [h1, ↓reduceIte] <;> split <;> omega

theorem par_worker_count_le_nfuncs (hw req cap nf : Nat) (hnf : 1 ≤ nf) :
    resolveWorkerCount hw req cap nf ≤ nf := by
  unfold resolveWorkerCount; dsimp; by_cases h1 : req = 0 <;> simp only [h1, ↓reduceIte] <;> split <;> omega

theorem par_worker_count_single_fn_is_one (hw req cap : Nat) :
    resolveWorkerCount hw req cap 1 = 1 := by
  unfold resolveWorkerCount; dsimp; by_cases h1 : req = 0 <;> simp only [h1, ↓reduceIte] <;> split <;> omega

theorem par_worker_count_req_one_is_one (hw cap nf : Nat) :
    resolveWorkerCount hw 1 cap nf = 1 := by
  unfold resolveWorkerCount; dsimp; split <;> omega

theorem par_worker_count_cap_one_is_one (hw req nf : Nat) :
    resolveWorkerCount hw req 1 nf = 1 := by
  unfold resolveWorkerCount; dsimp; by_cases h1 : req = 0 <;> simp only [h1, ↓reduceIte] <;> split <;> omega

/-- `backend/link/linker.taut`: function index remapping validity & reachability GC invariants. -/
def remapValid (oldToNew : List Int) (newCount : Int) : Prop :=
  ∀ x ∈ oldToNew, x = -1 ∨ (0 ≤ x ∧ x < newCount)

theorem link_remap_nil_valid (nc : Int) : remapValid [] nc := by
  intro x hx; cases hx

theorem link_remap_cons_valid (x : Int) (xs : List Int) (nc : Int)
    (hx : x = -1 ∨ (0 ≤ x ∧ x < nc)) (hxs : remapValid xs nc) :
    remapValid (x :: xs) nc := by
  intro y hy
  cases hy with
  | head => exact hx
  | tail _ hm => exact hxs y hm

theorem link_remap_nonneg_in_bounds (xs : List Int) (nc x : Int)
    (hv : remapValid xs nc) (hm : x ∈ xs) (hnn : 0 ≤ x) : x < nc := by
  rcases hv x hm with hneg | ⟨_, hlt⟩
  · omega
  · exact hlt

/-- `backend/pipeline/cabi_lower.taut`: C-ABI chunk alignment & copy-byte progress invariants. -/
def cabiChunkAlign (sz : Nat) : Nat :=
  if sz ≥ 8 then 8 else if sz ≥ 4 then 4 else if sz ≥ 2 then 2 else 1

theorem cabi_chunk_align_bounds (sz : Nat) :
    1 ≤ cabiChunkAlign sz ∧ cabiChunkAlign sz ≤ 8 := by
  unfold cabiChunkAlign; split <;> (try split) <;> (try split) <;> omega

theorem cabi_chunk_align_le_sz (sz : Nat) (h : sz ≥ 1) : cabiChunkAlign sz ≤ sz := by
  unfold cabiChunkAlign; split <;> (try split) <;> (try split) <;> omega

theorem cabi_chunk_align_is_pow2 (sz : Nat) :
    cabiChunkAlign sz = 1 ∨ cabiChunkAlign sz = 2 ∨
    cabiChunkAlign sz = 4 ∨ cabiChunkAlign sz = 8 := by
  unfold cabiChunkAlign; split <;> (try split) <;> (try split) <;> simp

theorem cabi_chunk_align_monotone (a b : Nat) (h : a ≤ b) :
    cabiChunkAlign a ≤ cabiChunkAlign b := by
  unfold cabiChunkAlign; split <;> (try split) <;> (try split) <;> (try split) <;>
    (try split) <;> (try split) <;> omega

theorem cabi_copy_step_strictly_decreases (rem : Nat) (h : rem ≥ 1) :
    rem - cabiChunkAlign rem < rem := by
  have h1 := cabi_chunk_align_bounds rem
  have h2 := cabi_chunk_align_le_sz rem h
  omega

/-- `backend/pipeline/targets_info.taut`: RFC 8259 hex-nibble ASCII encoding bounds (`0-9`, `a-f`). -/
def jsonHexNibble (n : Nat) : Nat :=
  let v := n % 16
  if v < 10 then 48 + v else 87 + v

theorem json_hex_nibble_valid_ascii (n : Nat) :
    (48 ≤ jsonHexNibble n ∧ jsonHexNibble n ≤ 57) ∨
    (97 ≤ jsonHexNibble n ∧ jsonHexNibble n ≤ 102) := by
  unfold jsonHexNibble; dsimp
  have hlt : n % 16 < 16 := Nat.mod_lt n (by omega)
  by_cases h : n % 16 < 10 <;> simp only [h, ↓reduceIte] <;> omega

theorem json_hex_nibble_injective_mod16 (a b : Nat) (ha : a < 16) (hb : b < 16)
    (heq : jsonHexNibble a = jsonHexNibble b) : a = b := by
  unfold jsonHexNibble at heq; dsimp at heq
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq
  by_cases h1 : a < 10 <;> by_cases h2 : b < 10 <;> simp only [h1, h2, ↓reduceIte] at heq <;> omega

theorem json_hex_nibble_printable (n : Nat) :
    32 ≤ jsonHexNibble n ∧ jsonHexNibble n ≤ 126 := by
  rcases json_hex_nibble_valid_ascii n with h | h <;> omega

/-- `verify/leaf_mc_a64.taut`, `leaf_mc_x64.taut`, `leaf_mc_rv64.taut`: branch/step offset arithmetic. -/
theorem leaf_mc_a64_word_aligned_step (n : Nat) : (4 * n) % 4 = 0 := by omega
theorem leaf_mc_a64_pc_rel_target_aligned (pc off : Int) (hpc : pc % 4 = 0) :
    (pc + off * 4) % 4 = 0 := by omega
theorem leaf_mc_rv_halfword_aligned_step (n : Nat) : (2 * n) % 2 = 0 := by omega
theorem leaf_mc_thumb_lsb_set (addr : Nat) : (addr ||| 1) % 2 = 1 := by
  have h0 : (addr ||| 1).testBit 0 = true := by simp
  rw [Nat.testBit_eq_decide_div_mod_eq] at h0
  simp only [Nat.pow_zero, Nat.div_one, decide_eq_true_eq] at h0
  exact h0
theorem leaf_mc_thumb_clear_lsb_even (addr : Nat) : (addr - addr % 2) % 2 = 0 := by omega

/-- `verify/cert/bv_loop_spec.taut` & `verify/cert/bv_ext_loop.taut`: loop cutpoint segment index safety. -/
theorem loop_cutpoint_header_lt_steps (hdr n : Nat) (h : hdr < n) : hdr ≤ n - 1 := by omega
theorem loop_cutpoint_nonempty_of_header (hdr n : Nat) (h : hdr < n) : 0 < n := by omega

/-- `backend/link/exe_elf.taut` / `exe_macho.taut` / `exe_pe.taut`: virtual-address file-offset congruence. -/
theorem elf_seg_vaddr_offset_congruent (vaddr off pg : Nat) (_hpg : pg ≥ 1)
    (hv : vaddr % pg = 0) (ho : off % pg = 0) :
    vaddr % pg = off % pg := by rw [hv, ho]

theorem elf_seg_page_shift_preserves_congruence (vaddr off k pg : Nat)
    (hc : vaddr % pg = off % pg) :
    (vaddr + k * pg) % pg = off % pg := by
  rw [Nat.add_mul_mod_self_right, hc]

theorem pe_rva_section_order (textRva textSize dataRva : Nat) (_hal : textSize ≥ 1)
    (hdata : dataRva = alignUp (textRva + textSize) 4096) :
    textRva + textSize ≤ dataRva ∧ dataRva % 4096 = 0 := by
  subst hdata
  exact ⟨align_up_ge _ _, align_up_page4k_divisible _⟩

theorem macho_text_data_page16k_disjoint (textVm textSz dataVm : Nat)
    (hdata : dataVm = alignUp (textVm + textSz) 16384) :
    textVm + textSz ≤ dataVm ∧ dataVm % 16384 = 0 := by
  subst hdata
  exact ⟨align_up_ge _ _, align_up_page16k_divisible _⟩

/-- `backend/verify/cost_audit.taut` & `perf_invariants.taut`: non-negative cost & pressure monotonicity. -/
theorem cost_audit_total_monotone (a1 a2 b1 b2 : Nat) (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    a1 + b1 ≤ a2 + b2 := by omega

theorem perf_pressure_max_comm (a b : Nat) : max a b = max b a := by omega
theorem perf_pressure_max_assoc (a b c : Nat) : max (max a b) c = max a (max b c) := by omega
theorem perf_pressure_spill_zero_when_fits (live avail : Nat) (h : live ≤ avail) :
    live - avail = 0 := by omega
theorem perf_pressure_spill_exact_when_exceeds (live avail : Nat) (h : avail < live) :
    live - avail + avail = live ∧ 0 < live - avail := by omega

/-- `tck/conformance.taut` & `tck/opt_fuzz.taut`: 6-way conformance equivalence relation & LCG bounds. -/
theorem tck_6way_all_eq_transitive (v1 v2 v3 v4 v5 v6 : Int)
    (h12 : v1 = v2) (h13 : v1 = v3) (h14 : v1 = v4) (h15 : v1 = v5) (h16 : v1 = v6) :
    v2 = v3 ∧ v3 = v4 ∧ v4 = v5 ∧ v5 = v6 := by omega

theorem tck_lcg_masked_range (x : Nat) : (x &&& 0x7fffffff) ≤ 0x7fffffff := by
  have h := Nat.and_le_right (n := x) (m := 0x7fffffff)
  exact h

theorem tck_fuzz_range_bounds (lo hi mag : Int) (hlo : lo ≤ hi) (_hmag : 0 ≤ mag) :
    lo ≤ lo + mag % (hi - lo + 1) ∧ lo + mag % (hi - lo + 1) ≤ hi := by
  have hpos : 0 < hi - lo + 1 := by omega
  have hm1 : 0 ≤ mag % (hi - lo + 1) := Int.emod_nonneg mag (by omega)
  have hm2 : mag % (hi - lo + 1) < hi - lo + 1 := Int.emod_lt_of_pos mag hpos
  omega

/-- `backend/link/thinlto.taut`: import budget & cold-call filtering invariants. -/
def thinLtoImportAllowed (isCold isRecursive bodyInsts budget : Nat) : Bool :=
  (isCold == 0) && (isRecursive == 0) && decide (bodyInsts ≤ budget)

theorem thinlto_neg_cold_never_imported (r insts bud : Nat) :
    thinLtoImportAllowed 1 r insts bud = false := rfl

theorem thinlto_neg_recursive_never_imported (c insts bud : Nat) :
    thinLtoImportAllowed c 1 insts bud = false := by
  cases c <;> rfl

theorem thinlto_neg_over_budget_rejected (c r insts bud : Nat) (h : insts > bud) :
    thinLtoImportAllowed c r insts bud = false := by
  unfold thinLtoImportAllowed
  have hd : decide (insts ≤ bud) = false := by simp; omega
  simp [hd]

theorem thinlto_monotone_budget (c r insts b1 b2 : Nat) (hle : b1 ≤ b2)
    (h : thinLtoImportAllowed c r insts b1 = true) :
    thinLtoImportAllowed c r insts b2 = true := by
  unfold thinLtoImportAllowed at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, by omega⟩

/-- `backend/link/ext_link.taut`: archive/object symbol resolution priority (app overrides lazy lib). -/
def resolveSymPriority (appDef libDef : Option Nat) : Option Nat :=
  match appDef with
  | some idx => some idx
  | none => libDef

theorem ext_link_app_def_wins (a : Nat) (l : Option Nat) :
    resolveSymPriority (some a) l = some a := rfl

theorem ext_link_fallback_to_lib (l : Option Nat) :
    resolveSymPriority none l = l := rfl

theorem ext_link_both_none_unresolved :
    resolveSymPriority none none = none := rfl

theorem ext_link_some_preserved (a l : Option Nat) (h : a.isSome ∨ l.isSome) :
    (resolveSymPriority a l).isSome = true := by
  cases a <;> cases l <;> simp_all [resolveSymPriority]

/-- `verify/smt_export.taut` & `verify/equiv.taut`: bitwidth & power-of-two modulus bounds. -/
theorem bv_width_pow2_pos (w : Nat) : 0 < 2 ^ w := Nat.two_pow_pos w
theorem bv_width_pow2_strict_mono (w1 w2 : Nat) (h : w1 < w2) : 2 ^ w1 < 2 ^ w2 :=
  Nat.pow_lt_pow_right (by omega) h
theorem bv_width_mask_lt_pow2 (w : Nat) : 2 ^ w - 1 < 2 ^ w := by
  have := Nat.two_pow_pos w; omega
theorem bv_u8_max_exact : 2 ^ 8 - 1 = 255 := rfl
theorem bv_u16_max_exact : 2 ^ 16 - 1 = 65535 := rfl
theorem bv_u32_max_exact : 2 ^ 32 - 1 = 4294967295 := rfl
theorem bv_s8_half_exact : 2 ^ 7 = 128 := rfl
theorem bv_s16_half_exact : 2 ^ 15 = 32768 := rfl
theorem bv_s32_half_exact : 2 ^ 31 = 2147483648 := rfl

/-- `verify/rule_prover.taut` & `verify/cert/bv_kir.taut`: full-width bitvector algebraic identities. -/
theorem kir_bv64_and_idem (x : BitVec 64) : x &&& x = x := BitVec.and_self
theorem kir_bv64_or_idem (x : BitVec 64) : x ||| x = x := BitVec.or_self
theorem kir_bv64_xor_self (x : BitVec 64) : x ^^^ x = 0#64 := BitVec.xor_self
theorem kir_bv64_xor_zero (x : BitVec 64) : x ^^^ 0#64 = x := BitVec.xor_zero
theorem kir_bv64_and_allones (x : BitVec 64) : x &&& BitVec.allOnes 64 = x := BitVec.and_allOnes
theorem kir_bv64_or_allones (x : BitVec 64) : x ||| BitVec.allOnes 64 = BitVec.allOnes 64 := BitVec.or_allOnes
theorem kir_bv64_not_not (x : BitVec 64) : ~~~(~~~x) = x := BitVec.not_not
theorem kir_bv64_demorgan_and (x y : BitVec 64) : ~~~(x &&& y) = ~~~x ||| ~~~y := BitVec.not_and
theorem kir_bv64_demorgan_or (x y : BitVec 64) : ~~~(x ||| y) = ~~~x &&& ~~~y := BitVec.not_or
theorem kir_bv64_xor_invol (x y : BitVec 64) : (x ^^^ y) ^^^ y = x := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
theorem kir_bv64_and_absorb (x y : BitVec 64) : x &&& (x ||| y) = x := by
  ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases x[i] <;> cases y[i] <;> rfl
theorem kir_bv64_or_absorb (x y : BitVec 64) : x ||| (x &&& y) = x := by
  ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases x[i] <;> cases y[i] <;> rfl
theorem kir_bv64_add_xor_and_identity (x y : BitVec 64) :
    (x &&& y) = 0#64 → x + y = x ||| y := fun h => BitVec.add_eq_or_of_and_eq_zero x y h
theorem kir_bv32_and_idem (x : BitVec 32) : x &&& x = x := BitVec.and_self
theorem kir_bv32_or_idem (x : BitVec 32) : x ||| x = x := BitVec.or_self
theorem kir_bv32_xor_self (x : BitVec 32) : x ^^^ x = 0#32 := BitVec.xor_self
theorem kir_bv32_xor_invol (x y : BitVec 32) : (x ^^^ y) ^^^ y = x := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
theorem kir_bv32_not_not (x : BitVec 32) : ~~~(~~~x) = x := BitVec.not_not
theorem kir_bv32_demorgan_and (x y : BitVec 32) : ~~~(x &&& y) = ~~~x ||| ~~~y := BitVec.not_and
theorem kir_bv32_demorgan_or (x y : BitVec 32) : ~~~(x ||| y) = ~~~x &&& ~~~y := BitVec.not_or
theorem kir_bv32_and_absorb (x y : BitVec 32) : x &&& (x ||| y) = x := by
  ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases x[i] <;> cases y[i] <;> rfl
theorem kir_bv32_or_absorb (x y : BitVec 32) : x ||| (x &&& y) = x := by
  ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases x[i] <;> cases y[i] <;> rfl
theorem kir_bv32_sub_self (x : BitVec 32) : x - x = 0#32 := by simp
theorem kir_bv64_sub_self (x : BitVec 64) : x - x = 0#64 := by simp
theorem kir_bv32_neg_neg (x : BitVec 32) : -(-x) = x := by simp
theorem kir_bv64_neg_neg (x : BitVec 64) : -(-x) = x := by simp
theorem kir_bv32_mul_one (x : BitVec 32) : x * 1#32 = x := by simp
theorem kir_bv64_mul_one (x : BitVec 64) : x * 1#64 = x := by simp
theorem kir_bv32_mul_zero (x : BitVec 32) : x * 0#32 = 0#32 := by simp
theorem kir_bv64_mul_zero (x : BitVec 64) : x * 0#64 = 0#64 := by simp

/-- `verify/cert/bv_a64.taut`, `bv_x64.taut`, `bv_rv64.taut`, `bv_rv32.taut`, `bv_arm32.taut`:
    register-file update & preservation (frame) laws for symbolic ISA executors. -/
def regUpdate {α : Type} (regs : Nat → α) (r : Nat) (v : α) : Nat → α :=
  fun i => if i = r then v else regs i

theorem sym_reg_read_after_write {α : Type} (regs : Nat → α) (r : Nat) (v : α) :
    regUpdate regs r v r = v := by simp [regUpdate]

theorem sym_reg_read_other_preserved {α : Type} (regs : Nat → α) (r1 r2 : Nat) (v : α) (hne : r1 ≠ r2) :
    regUpdate regs r1 v r2 = regs r2 := by simp [regUpdate, Ne.symm hne]

theorem sym_reg_write_overwrite {α : Type} (regs : Nat → α) (r : Nat) (v1 v2 : α) :
    regUpdate (regUpdate regs r v1) r v2 = regUpdate regs r v2 := by
  funext i; unfold regUpdate; split <;> rfl

theorem sym_reg_write_comm_distinct {α : Type} (regs : Nat → α) (r1 r2 : Nat) (v1 v2 : α) (hne : r1 ≠ r2) :
    regUpdate (regUpdate regs r1 v1) r2 v2 = regUpdate (regUpdate regs r2 v2) r1 v1 := by
  funext i; unfold regUpdate
  by_cases h1 : i = r1 <;> by_cases h2 : i = r2 <;> simp_all

theorem sym_reg_write_same_nop {α : Type} (regs : Nat → α) (r : Nat) :
    regUpdate regs r (regs r) = regs := by
  funext i; unfold regUpdate; split <;> simp_all

/-- Zero-register (`xzr`/`x0`) hardwired-zero wrapper for AArch64/RISC-V symbolic execution. -/
def regUpdateZeroGuard (regs : Nat → BitVec 64) (zr r : Nat) (v : BitVec 64) : Nat → BitVec 64 :=
  if r = zr then regs else regUpdate regs r v

theorem sym_zero_reg_immutable (regs : Nat → BitVec 64) (zr r : Nat) (v : BitVec 64)
    (hz : regs zr = 0#64) :
    regUpdateZeroGuard regs zr r v zr = 0#64 := by
  unfold regUpdateZeroGuard
  by_cases h : r = zr
  · simp [h, hz]
  · simp [h, regUpdate, Ne.symm h, hz]

theorem sym_zero_reg_write_ignored (regs : Nat → BitVec 64) (zr : Nat) (v : BitVec 64) :
    regUpdateZeroGuard regs zr zr v = regs := by
  simp [regUpdateZeroGuard]

theorem sym_zero_reg_nonzero_writes (regs : Nat → BitVec 64) (zr r : Nat) (v : BitVec 64) (hne : r ≠ zr) :
    regUpdateZeroGuard regs zr r v r = v := by
  simp [regUpdateZeroGuard, hne, regUpdate]

/-- Memory byte-store/load-after-store laws (`verify/cert/bv_mem.taut`, `bv_typed_mem.taut`). -/
def memWriteByte (mem : Nat → BitVec 8) (addr : Nat) (val : BitVec 8) : Nat → BitVec 8 :=
  fun i => if i = addr then val else mem i

def memWriteLE4 (mem : Nat → BitVec 8) (addr : Nat) (v : BitVec 32) : Nat → BitVec 8 :=
  let m0 := memWriteByte mem addr (v.truncate 8)
  let m1 := memWriteByte m0 (addr + 1) ((v >>> 8).truncate 8)
  let m2 := memWriteByte m1 (addr + 2) ((v >>> 16).truncate 8)
  memWriteByte m2 (addr + 3) ((v >>> 24).truncate 8)

def memReadLE4 (mem : Nat → BitVec 8) (addr : Nat) : BitVec 32 :=
  (mem addr).zeroExtend 32 |||
  ((mem (addr + 1)).zeroExtend 32 <<< 8) |||
  ((mem (addr + 2)).zeroExtend 32 <<< 16) |||
  ((mem (addr + 3)).zeroExtend 32 <<< 24)

theorem mem_byte_read_after_write (m : Nat → BitVec 8) (a : Nat) (v : BitVec 8) :
    memWriteByte m a v a = v := by simp [memWriteByte]

theorem mem_byte_read_disjoint (m : Nat → BitVec 8) (a b : Nat) (v : BitVec 8) (hne : a ≠ b) :
    memWriteByte m a v b = m b := by simp [memWriteByte, Ne.symm hne]

theorem mem_le4_read_after_write (m : Nat → BitVec 8) (a : Nat) (v : BitVec 32) :
    memReadLE4 (memWriteLE4 m a v) a = v := by
  unfold memReadLE4 memWriteLE4 memWriteByte
  have h01 : a ≠ a + 1 := by omega
  have h02 : a ≠ a + 2 := by omega
  have h03 : a ≠ a + 3 := by omega
  have h12 : a + 1 ≠ a + 2 := by omega
  have h13 : a + 1 ≠ a + 3 := by omega
  have h23 : a + 2 ≠ a + 3 := by omega
  simp only [↓reduceIte, h01, h02, h03, h12, h13, h23]
  apply bv32_ext_all
  refine nat_lt32_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp

theorem mem_le4_disjoint_preserved (m : Nat → BitVec 8) (a b : Nat) (v : BitVec 32)
    (hdisj : a + 4 ≤ b ∨ b + 4 ≤ a) :
    memReadLE4 (memWriteLE4 m a v) b = memReadLE4 m b := by
  unfold memReadLE4 memWriteLE4 memWriteByte
  have hne : ∀ d1 d2 : Nat, d1 < 4 → d2 < 4 → b + d1 ≠ a + d2 := by
    intro d1 d2 hd1 hd2; omega
  have ha0 : b ≠ a := by omega
  have ha1 : b ≠ a + 1 := by omega
  have ha2 : b ≠ a + 2 := by omega
  have ha3 : b ≠ a + 3 := by omega
  have hb0 : b + 1 ≠ a := by omega
  have hb1 : b + 1 ≠ a + 1 := by omega
  have hb2 : b + 1 ≠ a + 2 := by omega
  have hb3 : b + 1 ≠ a + 3 := by omega
  have hc0 : b + 2 ≠ a := by omega
  have hc1 : b + 2 ≠ a + 1 := by omega
  have hc2 : b + 2 ≠ a + 2 := by omega
  have hc3 : b + 2 ≠ a + 3 := by omega
  have hd0 : b + 3 ≠ a := by omega
  have hd1 : b + 3 ≠ a + 1 := by omega
  have hd2 : b + 3 ≠ a + 2 := by omega
  have hd3 : b + 3 ≠ a + 3 := by omega
  simp [ha0, ha1, ha2, ha3, hb0, hc0, hc1, hd0, hd1, hd2]

theorem mem_le4_overwrite_same_addr (m : Nat → BitVec 8) (a : Nat) (v1 v2 : BitVec 32) :
    memWriteLE4 (memWriteLE4 m a v1) a v2 = memWriteLE4 m a v2 := by
  funext i
  unfold memWriteLE4 memWriteByte
  by_cases h3 : i = a + 3 <;> by_cases h2 : i = a + 2 <;>
    by_cases h1 : i = a + 1 <;> by_cases h0 : i = a <;> simp_all

/-- `verify/cert/bv_x64.taut` / `bv_a64.taut`: 32-bit zero-extension write semantics & narrow truncation. -/
theorem bv64_zext32_hi32_zero (x : BitVec 32) (i : Nat) (hi : 32 ≤ i) (h64 : i < 64) :
    (x.zeroExtend 64)[i] = false := by
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_setWidth]
  have hlt : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (by decide)
  rw [Nat.mod_eq_of_lt hlt]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hi))

theorem bv64_trunc32_zext32_roundtrip (x : BitVec 32) :
    (x.zeroExtend 64).truncate 32 = x := by
  ext i hi; simp

theorem bv64_trunc16_zext16_roundtrip (x : BitVec 16) :
    (x.zeroExtend 64).truncate 16 = x := by
  ext i hi; simp

theorem bv64_trunc8_zext8_roundtrip (x : BitVec 8) :
    (x.zeroExtend 64).truncate 8 = x := by
  ext i hi; simp

theorem bv64_trunc32_sext32_roundtrip (x : BitVec 32) :
    (x.signExtend 64).truncate 32 = x := by
  ext i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, Nat.lt_trans hi (by decide : 32 < 64)]

theorem bv64_trunc16_sext16_roundtrip (x : BitVec 16) :
    (x.signExtend 64).truncate 16 = x := by
  ext i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, Nat.lt_trans hi (by decide : 16 < 64)]

theorem bv64_trunc8_sext8_roundtrip (x : BitVec 8) :
    (x.signExtend 64).truncate 8 = x := by
  ext i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, Nat.lt_trans hi (by decide : 8 < 64)]

theorem bv32_trunc16_sext16_roundtrip (x : BitVec 16) :
    (x.signExtend 32).truncate 16 = x := by
  ext i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, Nat.lt_trans hi (by decide : 16 < 32)]

theorem bv32_trunc8_sext8_roundtrip (x : BitVec 8) :
    (x.signExtend 32).truncate 8 = x := by
  ext i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, Nat.lt_trans hi (by decide : 8 < 32)]

theorem bv32_sext8_preserves_sign_bit (x : BitVec 8) :
    (x.signExtend 32)[31] = x[7] := by
  simp [BitVec.getElem_signExtend, BitVec.msb_eq_getLsbD_last]

theorem bv64_sext32_preserves_sign_bit (x : BitVec 32) :
    (x.signExtend 64)[63] = x[31] := by
  simp [BitVec.getElem_signExtend, BitVec.msb_eq_getLsbD_last]

theorem bv64_sext16_preserves_sign_bit (x : BitVec 16) :
    (x.signExtend 64)[63] = x[15] := by
  simp [BitVec.getElem_signExtend, BitVec.msb_eq_getLsbD_last]

theorem bv64_sext8_preserves_sign_bit (x : BitVec 8) :
    (x.signExtend 64)[63] = x[7] := by
  simp [BitVec.getElem_signExtend, BitVec.msb_eq_getLsbD_last]

/-- `verify/leaf_mc_pecoff.taut`, `backend/link/exe_pe.taut`: PE/COFF & Mach-O section alignment & magic checks. -/
theorem coff_machine_amd64_arm64_disjoint : (0x8664 : Nat) ≠ 0xaa64 := by decide
theorem elf_machine_ids_pairwise_disjoint :
    (62 : Nat) ≠ 183 ∧ (62 : Nat) ≠ 243 ∧ (183 : Nat) ≠ 243 ∧
    (3 : Nat) ≠ 40 ∧ (3 : Nat) ≠ 94 ∧ (40 : Nat) ≠ 94 := by decide

theorem pe_file_align_divides_sec_align : 4096 % 512 = 0 := rfl
theorem pe_align512_ge_and_div (v : Nat) : v ≤ alignUp v 512 ∧ alignUp v 512 % 512 = 0 :=
  ⟨align_up_ge v 512, align_up_divisible v 512 (by omega)⟩

theorem macho_codesig_slot_count_covers (codeLimit : Nat) :
    let slots := (codeLimit + 4095) / 4096
    codeLimit ≤ slots * 4096 := by
  dsimp; omega

theorem macho_codesig_slot_count_minimal (codeLimit : Nat) (hpos : codeLimit > 0) :
    let slots := (codeLimit + 4095) / 4096
    (slots - 1) * 4096 < codeLimit := by
  dsimp; omega

theorem macho_codesig_page_index_in_bounds (codeLimit off : Nat) (hoff : off < codeLimit) :
    off / 4096 < (codeLimit + 4095) / 4096 := by omega

/-- `verify/cert/bv_builder.taut`: `bignat_from_u64_bits` 30+30+4 limb decomposition exactness! -/
theorem bv64_limb_30_30_4_exact (v : BitVec 64) :
    let lo30 := v.toNat &&& 0x3fffffff
    let mid30 := (v.toNat >>> 30) &&& 0x3fffffff
    let hi4 := (v.toNat >>> 60) &&& 0xf
    (lo30 ||| (mid30 <<< 30) ||| (hi4 <<< 60)) = v.toNat := by
  dsimp
  have hv := v.isLt
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h1 : k < 30
  · have hm : (0x3fffffff : Nat).testBit k = true := by
      change (2 ^ 30 - 1).testBit k = true
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true h1
    have hge30 : ¬(30 ≤ k) := by omega
    have hge60 : ¬(60 ≤ k) := by omega
    simp [hm, hge30, hge60]
  · by_cases h2 : k < 60
    · have hm1 : (0x3fffffff : Nat).testBit k = false := by
        change (2 ^ 30 - 1).testBit k = false
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
      have hm2 : (0x3fffffff : Nat).testBit (k - 30) = true := by
        change (2 ^ 30 - 1).testBit (k - 30) = true
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
      have hge30 : 30 ≤ k := by omega
      have hge60 : ¬(60 ≤ k) := by omega
      have hadd : 30 + (k - 30) = k := by omega
      simp [hm1, hm2, hge30, hge60, hadd]
    · by_cases h3 : k < 64
      · have hm1 : (0x3fffffff : Nat).testBit k = false := by
          change (2 ^ 30 - 1).testBit k = false
          rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
        have hm2 : (0x3fffffff : Nat).testBit (k - 30) = false := by
          change (2 ^ 30 - 1).testBit (k - 30) = false
          rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
        have hm3 : (0xf : Nat).testBit (k - 60) = true := by
          change (2 ^ 4 - 1).testBit (k - 60) = true
          rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
        have hge30 : 30 ≤ k := by omega
        have hge60 : 60 ≤ k := by omega
        have hadd : 60 + (k - 60) = k := by omega
        simp [hm1, hm2, hm3, hge30, hge60, hadd]
      · have hm1 : (0x3fffffff : Nat).testBit k = false := by
          change (2 ^ 30 - 1).testBit k = false
          rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
        have hm2 : (0x3fffffff : Nat).testBit (k - 30) = false := by
          change (2 ^ 30 - 1).testBit (k - 30) = false
          rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
        have hm3 : (0xf : Nat).testBit (k - 60) = false := by
          change (2 ^ 4 - 1).testBit (k - 60) = false
          rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
        have hv0 : v.toNat.testBit k = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hm1, hm2, hm3, hv0]

theorem bv64_limb_30_30_4_bounds (v : BitVec 64) :
    (v.toNat &&& 0x3fffffff) < 2 ^ 30 ∧
    ((v.toNat >>> 30) &&& 0x3fffffff) < 2 ^ 30 ∧
    ((v.toNat >>> 60) &&& 0xf) < 2 ^ 4 := by
  refine ⟨?_, ?_, ?_⟩
  · have := Nat.and_le_right (n := v.toNat) (m := 0x3fffffff); omega
  · have := Nat.and_le_right (n := v.toNat >>> 30) (m := 0x3fffffff); omega
  · have := Nat.and_le_right (n := v.toNat >>> 60) (m := 0xf); omega

/-- `verify/leaf_mc_a64.taut` / `bv_ext_a64_dec.taut`: AArch64 21-bit & 12-bit signed range helpers. -/
def signExt21 (u : Int) : Int :=
  let m := u % 2097152
  if m ≥ 1048576 then m - 2097152 else m

def signExt26 (u : Int) : Int :=
  let m := u % 67108864
  if m ≥ 33554432 then m - 67108864 else m

def signExt12 (u : Int) : Int :=
  let m := u % 4096
  if m ≥ 2048 then m - 4096 else m

theorem a64_sext21_range (u : Int) : -1048576 ≤ signExt21 u ∧ signExt21 u ≤ 1048575 := by
  unfold signExt21; dsimp; by_cases h : u % 2097152 ≥ 1048576 <;> simp only [h, ↓reduceIte] <;> omega

theorem a64_sext21_exact (z : Int) (hlo : -1048576 ≤ z) (hhi : z ≤ 1048575) :
    signExt21 z = z := by
  unfold signExt21; dsimp; by_cases h : z % 2097152 ≥ 1048576 <;> simp only [h, ↓reduceIte] <;> omega

theorem a64_sext21_idempotent (u : Int) : signExt21 (signExt21 u) = signExt21 u := by
  unfold signExt21; dsimp
  by_cases h : u % 2097152 ≥ 1048576 <;> simp only [h, ↓reduceIte]
  · have hm : (u % 2097152 - 2097152) % 2097152 = u % 2097152 := by omega
    simp only [hm, h, ↓reduceIte]
  · have hm : (u % 2097152) % 2097152 = u % 2097152 := by omega
    simp only [hm, h, ↓reduceIte]

theorem a64_sext26_range (u : Int) : -33554432 ≤ signExt26 u ∧ signExt26 u ≤ 33554431 := by
  unfold signExt26; dsimp; by_cases h : u % 67108864 ≥ 33554432 <;> simp only [h, ↓reduceIte] <;> omega

theorem a64_sext26_exact (z : Int) (hlo : -33554432 ≤ z) (hhi : z ≤ 33554431) :
    signExt26 z = z := by
  unfold signExt26; dsimp; by_cases h : z % 67108864 ≥ 33554432 <;> simp only [h, ↓reduceIte] <;> omega

theorem a64_sext26_idempotent (u : Int) : signExt26 (signExt26 u) = signExt26 u := by
  unfold signExt26; dsimp
  by_cases h : u % 67108864 ≥ 33554432 <;> simp only [h, ↓reduceIte]
  · have hm : (u % 67108864 - 67108864) % 67108864 = u % 67108864 := by omega
    simp only [hm, h, ↓reduceIte]
  · have hm : (u % 67108864) % 67108864 = u % 67108864 := by omega
    simp only [hm, h, ↓reduceIte]

theorem a64_sext12_range (u : Int) : -2048 ≤ signExt12 u ∧ signExt12 u ≤ 2047 := by
  unfold signExt12; dsimp; by_cases h : u % 4096 ≥ 2048 <;> simp only [h, ↓reduceIte] <;> omega

theorem a64_sext12_exact (z : Int) (hlo : -2048 ≤ z) (hhi : z ≤ 2047) :
    signExt12 z = z := by
  unfold signExt12; dsimp; by_cases h : z % 4096 ≥ 2048 <;> simp only [h, ↓reduceIte] <;> omega

theorem a64_sext12_idempotent (u : Int) : signExt12 (signExt12 u) = signExt12 u := by
  unfold signExt12; dsimp
  by_cases h : u % 4096 ≥ 2048 <;> simp only [h, ↓reduceIte]
  · have hm : (u % 4096 - 4096) % 4096 = u % 4096 := by omega
    simp only [hm, h, ↓reduceIte]
  · have hm : (u % 4096) % 4096 = u % 4096 := by omega
    simp only [hm, h, ↓reduceIte]

/-- `verify/cert/bv_x64.taut`: x86_64 64-bit signed subtraction overflow flag exactness. -/
theorem x64_sub_of_iff_sign_change (a b : BitVec 64) :
    (((a ^^^ b) &&& (a ^^^ (a - b)))[63]) =
      ((a[63] != b[63]) && (a[63] != (a - b)[63])) := by
  simp

theorem x64_add_of_iff_sign_change (a b : BitVec 64) :
    ((((a + b) ^^^ a) &&& ((a + b) ^^^ b))[63]) =
      (((a + b)[63] != a[63]) && ((a + b)[63] != b[63])) := by
  simp

theorem x64_sub_of_same_sign_false (a b : BitVec 64) (h : a[63] = b[63]) :
    (((a ^^^ b) &&& (a ^^^ (a - b)))[63]) = false := by
  simp [h]

theorem x64_add_of_diff_sign_false (a b : BitVec 64) (h : a[63] ≠ b[63]) :
    ((((a + b) ^^^ a) &&& ((a + b) ^^^ b))[63]) = false := by
  simp only [BitVec.getElem_and, BitVec.getElem_xor]
  cases ha : a[63] <;> cases hb : b[63] <;> cases hs : (a + b)[63] <;> simp_all

theorem x86_sub_of_same_sign_false (a b : BitVec 32) (h : a[31] = b[31]) :
    (((a ^^^ b) &&& (a ^^^ (a - b)))[31]) = false := by
  simp [h]

theorem x86_add_of_diff_sign_false (a b : BitVec 32) (h : a[31] ≠ b[31]) :
    ((((a + b) ^^^ a) &&& ((a + b) ^^^ b))[31]) = false := by
  simp only [BitVec.getElem_and, BitVec.getElem_xor]
  cases ha : a[31] <;> cases hb : b[31] <;> cases hs : (a + b)[31] <;> simp_all

/-- `tck/sim_x86_32.taut`: BSWAP32 involution (`0F C8..CF`). -/
def bswap32 (v : BitVec 32) : BitVec 32 :=
  ((v &&& 255#32) <<< 24) |||
  (((v >>> 8) &&& 255#32) <<< 16) |||
  (((v >>> 16) &&& 255#32) <<< 8) |||
  ((v >>> 24) &&& 255#32)

theorem tck_x86_bswap32_involution (v : BitVec 32) : bswap32 (bswap32 v) = v := by
  apply bv32_ext_all
  refine nat_lt32_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (unfold bswap32; simp)

theorem tck_x86_bswap32_zero : bswap32 0#32 = 0#32 := rfl
theorem tck_x86_bswap32_allones : bswap32 0xffffffff#32 = 0xffffffff#32 := rfl
theorem tck_x86_bswap32_example : bswap32 0x12345678#32 = 0x78563412#32 := rfl
theorem tck_x86_bswap32_injective (a b : BitVec 32) (h : bswap32 a = bswap32 b) : a = b := by
  have := congrArg bswap32 h
  rwa [tck_x86_bswap32_involution, tck_x86_bswap32_involution] at this

/-- `tck/sim_x86_32.taut`: 32-bit ROL/ROR inverse laws (`C1/D3 /0 /1`). -/
def rol32 (v : BitVec 32) (k : Nat) : BitVec 32 := BitVec.rotateLeft v k
def ror32 (v : BitVec 32) (k : Nat) : BitVec 32 := BitVec.rotateRight v k

theorem tck_x86_rol32_zero (v : BitVec 32) : rol32 v 0 = v := by
  ext i hi; unfold rol32; simp [BitVec.getElem_rotateLeft]
theorem tck_x86_ror32_zero (v : BitVec 32) : ror32 v 0 = v := by
  ext i hi; unfold ror32; simp [BitVec.getElem_rotateRight, hi]
theorem tck_x86_rol32_ror32_inverse (v : BitVec 32) (k : Nat) : ror32 (rol32 v k) k = v := by
  ext i hi
  unfold rol32 ror32
  simp only [BitVec.getElem_rotateRight, BitVec.getElem_rotateLeft]
  split <;> split <;> (congr 1; omega)

theorem tck_x86_ror32_rol32_inverse (v : BitVec 32) (k : Nat) : rol32 (ror32 v k) k = v := by
  ext i hi
  unfold rol32 ror32
  simp only [BitVec.getElem_rotateLeft, BitVec.getElem_rotateRight]
  split <;> split <;> (congr 1; omega)

theorem tck_x86_rol32_mod32 (v : BitVec 32) (k : Nat) : rol32 v (k % 32) = rol32 v k := by
  ext i hi
  unfold rol32
  simp only [BitVec.getElem_rotateLeft]
  simp

theorem tck_x86_ror32_mod32 (v : BitVec 32) (k : Nat) : ror32 v (k % 32) = ror32 v k := by
  ext i hi
  unfold ror32
  simp only [BitVec.getElem_rotateRight]
  simp

/-- `verify/pins.taut`: identifier byte classification disjointness & ASCII closure. -/
def pinIsIdentStart (c : Nat) : Bool :=
  (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 95
def pinIsDigit (c : Nat) : Bool := 48 ≤ c && c ≤ 57
def pinIsIdentCont (c : Nat) : Bool := pinIsIdentStart c || pinIsDigit c

theorem pin_ident_start_disjoint_digit (c : Nat) : !(pinIsIdentStart c && pinIsDigit c) := by
  unfold pinIsIdentStart pinIsDigit
  by_cases h1 : 48 ≤ c ∧ c ≤ 57 <;> simp_all <;> omega

theorem pin_ident_start_implies_cont (c : Nat) (h : pinIsIdentStart c = true) :
    pinIsIdentCont c = true := by
  simp [pinIsIdentCont, h]

theorem pin_digit_implies_cont (c : Nat) (h : pinIsDigit c = true) :
    pinIsIdentCont c = true := by
  simp [pinIsIdentCont, h]

theorem pin_ident_cont_is_printable_ascii (c : Nat) (h : pinIsIdentCont c = true) :
    33 ≤ c ∧ c ≤ 126 := by
  unfold pinIsIdentCont pinIsIdentStart pinIsDigit at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  omega

theorem pin_whitespace_not_ident_cont :
    pinIsIdentCont 32 = false ∧ pinIsIdentCont 9 = false ∧
    pinIsIdentCont 10 = false ∧ pinIsIdentCont 13 = false := by
  decide

/-- `backend/link/cabi_merge.taut`: structural list equality reflexivity & symmetry. -/
theorem cabi_list_eq_refl {α : Type} [DecidableEq α] (xs : List α) : (xs == xs) = true := by
  simp

theorem cabi_list_eq_symm {α : Type} [DecidableEq α] (xs ys : List α) :
    (xs == ys) = (ys == xs) := by
  by_cases h : xs = ys
  · subst h; simp
  · have h' : ys ≠ xs := Ne.symm h
    have b1 : (xs == ys) = false := beq_eq_false_iff_ne.mpr h
    have b2 : (ys == xs) = false := beq_eq_false_iff_ne.mpr h'
    rw [b1, b2]

theorem cabi_list_eq_len {α : Type} [DecidableEq α] (xs ys : List α) (h : (xs == ys) = true) :
    xs.length = ys.length := by
  simp only [beq_iff_eq] at h; rw [h]

/-- `verify/leaf_mc_refine.taut`: SHA-256 hex digest length & character validation. -/
def isHexLowerByte (b : Nat) : Bool := (48 ≤ b && b ≤ 57) || (97 ≤ b && b ≤ 102)

theorem sha256_hex_nibble_is_hex_lower (n : Nat) : isHexLowerByte (jsonHexNibble n) = true := by
  unfold isHexLowerByte jsonHexNibble; dsimp
  have hlt : n % 16 < 16 := Nat.mod_lt n (by omega)
  by_cases h : n % 16 < 10 <;> simp only [h, ↓reduceIte] <;> simp <;> omega

theorem sha256_hex_lower_is_ascii (b : Nat) (h : isHexLowerByte b = true) :
    48 ≤ b ∧ b ≤ 102 := by
  unfold isHexLowerByte at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem sha256_hex_rejects_uppercase :
    isHexLowerByte 65 = false ∧ isHexLowerByte 70 = false := by decide

theorem sha256_hex_rejects_space_and_nul :
    isHexLowerByte 0 = false ∧ isHexLowerByte 32 = false := by decide

/-- `verify/cert/mc_cert_v2.taut`: `BvStepKind` tag encoding injectivity (0..13). -/
inductive BvStepKind where
  | init | range | intersect | eqLeft | eqRight | leUpper | leLower
  | ltUpper | ltLower | addExact | subExact | addMod | contradiction | subMod
  deriving DecidableEq, Repr

def bvStepKindTag : BvStepKind → Nat
  | .init => 0 | .range => 1 | .intersect => 2 | .eqLeft => 3 | .eqRight => 4
  | .leUpper => 5 | .leLower => 6 | .ltUpper => 7 | .ltLower => 8
  | .addExact => 9 | .subExact => 10 | .addMod => 11 | .contradiction => 12 | .subMod => 13

def bvStepKindFromTag : Nat → Option BvStepKind
  | 0 => some .init | 1 => some .range | 2 => some .intersect | 3 => some .eqLeft | 4 => some .eqRight
  | 5 => some .leUpper | 6 => some .leLower | 7 => some .ltUpper | 8 => some .ltLower
  | 9 => some .addExact | 10 => some .subExact | 11 => some .addMod | 12 => some .contradiction
  | 13 => some .subMod | _ => none

theorem bv_step_kind_tag_roundtrip (k : BvStepKind) :
    bvStepKindFromTag (bvStepKindTag k) = some k := by
  cases k <;> rfl

theorem bv_step_kind_tag_injective (k1 k2 : BvStepKind)
    (h : bvStepKindTag k1 = bvStepKindTag k2) : k1 = k2 := by
  cases k1 <;> cases k2 <;> simp_all [bvStepKindTag]

theorem bv_step_kind_tag_bounded (k : BvStepKind) : bvStepKindTag k ≤ 13 := by
  cases k <;> decide

theorem bv_step_kind_invalid_tag_none (t : Nat) (h : t ≥ 14) :
    bvStepKindFromTag t = none := by
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => omega
  | n + 14 => rfl

/-- `verify/cert/mc_cert_v2.taut`: `McTargetArch` & `McObjFormat` label roundtrip bijections. -/
inductive McArch where
  | aarch64 | x86_64 | riscv64 | riscv32 | thumbv7em | unknown
  deriving DecidableEq, Repr

def mcArchLabel : McArch → String
  | .aarch64 => "aarch64" | .x86_64 => "x86_64" | .riscv64 => "riscv64"
  | .riscv32 => "riscv32" | .thumbv7em => "thumbv7em" | .unknown => "unknown"

def mcArchParse (s : String) : McArch :=
  if s == "aarch64" then .aarch64
  else if s == "x86_64" then .x86_64
  else if s == "riscv64" then .riscv64
  else if s == "riscv32" then .riscv32
  else if s == "thumbv7em" then .thumbv7em
  else .unknown

theorem mc_arch_label_parse_roundtrip (a : McArch) : mcArchParse (mcArchLabel a) = a := by
  cases a <;> decide

theorem mc_arch_label_injective (a b : McArch) (h : mcArchLabel a = mcArchLabel b) : a = b := by
  cases a <;> cases b <;> simp_all [mcArchLabel]

inductive McFmt where
  | macho | elf64 | pecoff | elf32 | unknown
  deriving DecidableEq, Repr

def mcFmtLabel : McFmt → String
  | .macho => "macho" | .elf64 => "elf64" | .pecoff => "pecoff"
  | .elf32 => "elf32" | .unknown => "unknown"

def mcFmtParse (s : String) : McFmt :=
  if s == "macho" then .macho
  else if s == "elf64" then .elf64
  else if s == "pecoff" then .pecoff
  else if s == "elf32" then .elf32
  else .unknown

theorem mc_fmt_label_parse_roundtrip (f : McFmt) : mcFmtParse (mcFmtLabel f) = f := by
  cases f <;> decide

theorem mc_fmt_label_injective (a b : McFmt) (h : mcFmtLabel a = mcFmtLabel b) : a = b := by
  cases a <;> cases b <;> simp_all [mcFmtLabel]

/-- `verify/cert/mc_cert_v2.taut`: `McVerdict` label roundtrip & fail-closed default. -/
def mcVerdictLabel : McVerdict → String
  | .refinedMachineCode => "RefinedMachineCode"
  | .refuted => "Refuted"
  | .unsupported => "Unsupported"

def mcVerdictParse (s : String) : McVerdict :=
  if s == "RefinedMachineCode" then .refinedMachineCode
  else if s == "Refuted" then .refuted
  else .unsupported

theorem mc_verdict_label_parse_roundtrip (v : McVerdict) : mcVerdictParse (mcVerdictLabel v) = v := by
  cases v <;> decide

theorem mc_verdict_parse_unknown_fails_closed (s : String)
    (h1 : s ≠ "RefinedMachineCode") (h2 : s ≠ "Refuted") :
    mcVerdictParse s = .unsupported := by
  simp [mcVerdictParse, h1, h2]

/-- `backend/pipeline/fn_byte_cache.taut`: `FnCacheMode` parser totality & roundtrip. -/
inductive FnCacheMode where
  | disabled | readWrite | verify
  deriving DecidableEq, Repr

def parseFnCacheMode (s : String) : Option FnCacheMode :=
  if s == "" || s == "rw" || s == "readwrite" || s == "on" || s == "1" then some .readWrite
  else if s == "verify" || s == "check" || s == "diff" then some .verify
  else if s == "off" || s == "disabled" || s == "none" || s == "0" then some .disabled
  else none

theorem fbc_parse_mode_canonical_valid :
    parseFnCacheMode "rw" = some .readWrite ∧
    parseFnCacheMode "verify" = some .verify ∧
    parseFnCacheMode "off" = some .disabled := by decide

theorem fbc_parse_mode_invalid_rejected :
    parseFnCacheMode "bogus" = none ∧
    parseFnCacheMode "2" = none ∧
    parseFnCacheMode "RW" = none := by decide

/-- `verify/cert/bv_builder.taut`: balanced binary OR-tree height & chunk splitting progress. -/
theorem bv_or_tree_even_split_decreases (w : Nat) (h : w > 1) (heven : w % 2 = 0) :
    w / 2 < w ∧ 2 * (w / 2) = w := by omega

theorem bv_or_tree_odd_split_decreases (w : Nat) (h : w > 1) (hodd : w % 2 = 1) :
    w / 2 + 1 < w ∧ 2 * (w / 2) + 1 = w := by omega

theorem bv_or_tree_next_width_pos (w : Nat) (h : w > 1) :
    (if w / 2 * 2 < w then w / 2 + 1 else w / 2) ≥ 1 := by
  split <;> omega

theorem bv_or_tree_next_width_strictly_lt (w : Nat) (h : w > 1) :
    (if w / 2 * 2 < w then w / 2 + 1 else w / 2) < w := by
  split <;> omega

/-- `verify/cert/bv_a64.taut` & `bv_x64.taut`: 64-bit shift count masking semantics (`sh & 63`, `sh & 31`). -/
theorem bv64_shift_mask_lt64 (sh : Nat) : (sh &&& 63) < 64 := by
  have := Nat.and_le_right (n := sh) (m := 63); omega

theorem bv32_shift_mask_lt32 (sh : Nat) : (sh &&& 31) < 32 := by
  have := Nat.and_le_right (n := sh) (m := 31); omega

theorem bv16_shift_mask_lt16 (sh : Nat) : (sh &&& 15) < 16 := by
  have := Nat.and_le_right (n := sh) (m := 15); omega

theorem bv8_shift_mask_lt8 (sh : Nat) : (sh &&& 7) < 8 := by
  have := Nat.and_le_right (n := sh) (m := 7); omega

theorem bv64_shift0_ident (x : BitVec 64) : x <<< 0 = x ∧ x >>> 0 = x := by simp
theorem bv32_shift0_ident (x : BitVec 32) : x <<< 0 = x ∧ x >>> 0 = x := by simp

/-- `tck/sim_rv32.taut` & `verify/leaf_mc_rv32.taut`: RV32 B-type / J-type / S-type bit-field bounds. -/
theorem rv32_btype_imm13_even (b12 b11 b10_5 b4_1 : Nat) :
    (((b12 % 2) <<< 12) ||| ((b11 % 2) <<< 11) ||| ((b10_5 % 64) <<< 5) ||| ((b4_1 % 16) <<< 1)) % 2 = 0 := by
  have h0 : ((((b12 % 2) <<< 12) ||| ((b11 % 2) <<< 11) ||| ((b10_5 % 64) <<< 5) ||| ((b4_1 % 16) <<< 1))).testBit 0 = false := by
    simp
  rw [Nat.testBit_eq_decide_div_mod_eq] at h0
  simp only [Nat.pow_zero, Nat.div_one, decide_eq_false_iff_not] at h0
  omega

theorem rv32_jtype_imm21_even (b20 b19_12 b11 b10_1 : Nat) :
    (((b20 % 2) <<< 20) ||| ((b19_12 % 256) <<< 12) ||| ((b11 % 2) <<< 11) ||| ((b10_1 % 1024) <<< 1)) % 2 = 0 := by
  have h0 : ((((b20 % 2) <<< 20) ||| ((b19_12 % 256) <<< 12) ||| ((b11 % 2) <<< 11) ||| ((b10_1 % 1024) <<< 1))).testBit 0 = false := by
    simp
  rw [Nat.testBit_eq_decide_div_mod_eq] at h0
  simp only [Nat.pow_zero, Nat.div_one, decide_eq_false_iff_not] at h0
  omega

theorem rv32_jalr_target_clears_lsb (x : BitVec 32) : ((x &&& 0xfffffffe#32)[0]) = false := by
  simp

theorem rv32_stype_imm12_bounds (hi lo : Nat) :
    (((hi % 128) <<< 5) ||| (lo % 32)) < 4096 := by
  have h1 : hi % 128 < 128 := Nat.mod_lt _ (by omega)
  have h2 : lo % 32 < 32 := Nat.mod_lt _ (by omega)
  have hsh : ((hi % 128) <<< 5) = (hi % 128) * 32 := by rw [Nat.shiftLeft_eq]
  have hlt1 : ((hi % 128) <<< 5) < 2 ^ 12 := by omega
  have hlt2 : lo % 32 < 2 ^ 12 := by omega
  have hbv : (BitVec.ofNat 12 ((hi % 128) <<< 5) ||| BitVec.ofNat 12 (lo % 32)).toNat =
      (((hi % 128) <<< 5) ||| (lo % 32)) := by
    rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  rw [← hbv]
  exact (BitVec.ofNat 12 ((hi % 128) <<< 5) ||| BitVec.ofNat 12 (lo % 32)).isLt

/-- `backend/link/direct_exe.taut` & `backend/link/exe_macho.taut`: Mach-O / ELF / PE entry offset bounds. -/
theorem direct_exe_entry_off_zero_valid (codeLen : Nat) (h : codeLen > 0) :
    directExeEntrySafe true true 0 codeLen = true := by
  unfold directExeEntrySafe; simp [h]

theorem direct_exe_entry_off_zero_code_rejected (off : Int) :
    directExeEntrySafe true true off 0 = false := by
  unfold directExeEntrySafe; simp

/-- `verify/leaf_mc_x64_sym.taut`: x86_64 division fastpath classification (unsigned zero-hi vs signed sext-hi). -/
def x64DivFastpathKind (isSigned hiIsZero hiIsSext : Bool) : Nat :=
  if !isSigned then
    if hiIsZero then 1 else 0
  else
    if hiIsSext then 2 else 0

theorem x64_div_fastpath_udiv_zero_hi : x64DivFastpathKind false true false = 1 := rfl
theorem x64_div_fastpath_udiv_nonzero_hi_rejected (hs : Bool) : x64DivFastpathKind false false hs = 0 := rfl
theorem x64_div_fastpath_sdiv_sext_hi (hz : Bool) : x64DivFastpathKind true hz true = 2 := rfl
theorem x64_div_fastpath_sdiv_non_sext_hi_rejected (hz : Bool) : x64DivFastpathKind true hz false = 0 := rfl
theorem x64_div_fastpath_disjoint (z1 s1 z2 s2 : Bool) :
    x64DivFastpathKind false z1 s1 ≠ 2 ∧ x64DivFastpathKind true z2 s2 ≠ 1 := by
  cases z1 <;> cases s1 <;> cases z2 <;> cases s2 <;> decide

/-- `backend/verify/stack_wcsu.taut`: cross-target stack profile monotonicity & target-only bounds. -/
def targetStackDefaultLimit (archTag : Nat) : Nat :=
  match archTag with
  | 0 => 65536   -- aarch64
  | 1 => 65536   -- x86_64
  | 2 => 65536   -- riscv64
  | 3 => 16384   -- x86_32
  | 4 => 8192    -- riscv32
  | 5 => 4096    -- arm32-thumb2
  | 6 => 4096    -- xtensa
  | _ => 4096

theorem wcsu_target_default_limit_ge_4096 (t : Nat) :
    4096 ≤ targetStackDefaultLimit t := by
  unfold targetStackDefaultLimit; split <;> omega

theorem wcsu_target_default_limit_aligned_4096 (t : Nat) :
    targetStackDefaultLimit t % 4096 = 0 := by
  unfold targetStackDefaultLimit; split <;> decide

theorem wcsu_target_64bit_limits_ge_embedded (t64 temb : Nat) (h64 : t64 ≤ 2) (hemb : 4 ≤ temb) :
    targetStackDefaultLimit temb ≤ targetStackDefaultLimit t64 := by
  have h1 : targetStackDefaultLimit t64 = 65536 := by
    match t64 with
    | 0 | 1 | 2 => rfl
    | _ + 3 => omega
  have h2 : targetStackDefaultLimit temb ≤ 8192 := by
    match temb with
    | 0 | 1 | 2 | 3 => omega
    | 4 => decide
    | 5 => decide
    | 6 => decide
    | _ + 7 => change 4096 ≤ 8192; decide
  omega

/-- `verify/reentrancy_audit.taut`: zero-mutable-global reentrancy soundness invariants. -/
def reentrancyClean (mutGlobalsCount violationsCount : Nat) : Bool :=
  (mutGlobalsCount == 0) && (violationsCount == 0)

theorem reentrancy_clean_iff (m v : Nat) :
    reentrancyClean m v = true ↔ (m = 0 ∧ v = 0) := by
  simp [reentrancyClean]

theorem reentrancy_neg_any_mut_global_fails (m v : Nat) (hm : m > 0) :
    reentrancyClean m v = false := by
  unfold reentrancyClean
  have hne : (m == 0) = false := by simp [beq_eq_false_iff_ne]; omega
  simp [hne]

theorem reentrancy_neg_any_violation_fails (m v : Nat) (hv : v > 0) :
    reentrancyClean m v = false := by
  unfold reentrancyClean
  have hne : (v == 0) = false := by simp [beq_eq_false_iff_ne]; omega
  simp [hne]

/-- `backend/pipeline/driver.taut`: DWARF line interpolation monotonicity & alignment. -/
theorem dwarf_interp_pc_in_bounds (sPc ePc ei nEx stride : Nat)
    (hle : sPc < ePc) (_hstride : stride ≥ 1) (hei : ei < nEx) :
    let rawPc := sPc + ((ei + 1) * (ePc - sPc)) / (nEx + 1)
    sPc ≤ rawPc ∧ rawPc < ePc := by
  dsimp
  have hnum : (ei + 1) * (ePc - sPc) < (ePc - sPc) * (nEx + 1) := by
    rw [Nat.mul_comm (ePc - sPc) (nEx + 1)]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hdiv : ((ei + 1) * (ePc - sPc)) / (nEx + 1) < ePc - sPc := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    exact hnum
  exact ⟨Nat.le_add_right _ _, by omega⟩

theorem dwarf_aligned_pc_divisible (rawPc stride : Nat) (_hs : stride ≥ 1) :
    (rawPc - rawPc % stride) % stride = 0 := by
  have hle : rawPc % stride ≤ rawPc := Nat.mod_le rawPc stride
  have hdm := Nat.div_add_mod rawPc stride
  have heq : rawPc - rawPc % stride = stride * (rawPc / stride) := by omega
  rw [heq, Nat.mul_mod_right]

theorem dwarf_aligned_pc_le_raw (rawPc stride : Nat) :
    rawPc - rawPc % stride ≤ rawPc := Nat.sub_le _ _

/-- `verify/cert/bv_ext_a64_dec.taut`: AArch64 `reg_bit` single-bit mask orthogonality (`0..31`). -/
def a64RegBit (r : Nat) : BitVec 32 :=
  if r < 32 then 1#32 <<< r else 0#32

theorem ext_a64_reg_bit_self_set (r : Nat) (hr : r < 32) :
    (a64RegBit r)[r] = true := by
  unfold a64RegBit
  simp only [hr, ↓reduceIte]
  rw [← BitVec.getLsbD_eq_getElem hr, BitVec.getLsbD_shiftLeft]
  simp [hr]

theorem ext_a64_reg_bit_other_clear (r1 r2 : Nat) (hr1 : r1 < 32) (hr2 : r2 < 32) (hne : r1 ≠ r2) :
    (a64RegBit r1)[r2] = false := by
  unfold a64RegBit
  simp only [hr1, ↓reduceIte]
  rw [← BitVec.getLsbD_eq_getElem hr2, BitVec.getLsbD_shiftLeft]
  by_cases hge : r1 ≤ r2
  · have h1 : (1#32).getLsbD (r2 - r1) = false := by
      rw [BitVec.getLsbD_eq_getElem (by omega)]
      exact bv32_bit_false_of_lt (k := 1) (by decide) (by omega) (by omega)
    simp [h1]
  · simp [hge]

theorem ext_a64_reg_bit_disjoint (r1 r2 : Nat) (hr1 : r1 < 32) (hr2 : r2 < 32) (hne : r1 ≠ r2) :
    (a64RegBit r1 &&& a64RegBit r2) = 0#32 := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_zero]
  by_cases h1 : i = r1
  · subst h1
    rw [ext_a64_reg_bit_other_clear r2 i hr2 hr1 (Ne.symm hne), Bool.and_false]
  · rw [ext_a64_reg_bit_other_clear r1 i hr1 hi (Ne.symm h1), Bool.false_and]

theorem ext_a64_reg_bit_oor_zero (r : Nat) (hr : 32 ≤ r) : a64RegBit r = 0#32 := by
  unfold a64RegBit
  have h : ¬(r < 32) := by omega
  simp only [h, ↓reduceIte]

theorem ext_a64_callee_fp_disjoint_caller_fp (r : Nat) :
    let isCallee := 8 ≤ r && r ≤ 15
    let isCallerLow := r < 8
    let isCallerHigh := 16 ≤ r && r < 32
    !(isCallee && isCallerLow) ∧ !(isCallee && isCallerHigh) ∧ !(isCallerLow && isCallerHigh) := by
  dsimp; refine ⟨?_, ?_, ?_⟩ <;> (by_cases h1 : r < 8 <;> by_cases h2 : 8 ≤ r ∧ r ≤ 15 <;> by_cases h3 : 16 ≤ r ∧ r < 32 <;> simp_all <;> omega)

theorem ext_a64_fp_bank_partition_complete (r : Nat) (hr : r < 32) :
    (r < 8) ∨ (8 ≤ r ∧ r ≤ 15) ∨ (16 ≤ r ∧ r < 32) := by omega

/-- `verify/leaf_mc_x64.taut`: x86_64 SysV vs Win64 arg-register uniqueness & bounds. -/
def x64ArgReg (isWin64 : Bool) (idx : Nat) : Option Nat :=
  if isWin64 then
    match idx with | 0 => some 1 | 1 => some 2 | 2 => some 8 | 3 => some 9 | _ => none
  else
    match idx with | 0 => some 7 | 1 => some 6 | 2 => some 2 | 3 => some 1 | 4 => some 8 | 5 => some 9 | _ => none

theorem x64_arg_reg_sysv_injective (i j : Nat) (hi : i < 6) (hj : j < 6)
    (heq : x64ArgReg false i = x64ArgReg false j) : i = j := by
  have hall : ∀ a, a < 6 → ∀ b, b < 6 → x64ArgReg false a = x64ArgReg false b → a = b := by
    refine nat_lt6_all ?_ ?_ ?_ ?_ ?_ ?_ <;> (refine nat_lt6_all ?_ ?_ ?_ ?_ ?_ ?_ <;> decide)
  exact hall i hi j hj heq

theorem x64_arg_reg_win64_injective (i j : Nat) (hi : i < 4) (hj : j < 4)
    (heq : x64ArgReg true i = x64ArgReg true j) : i = j := by
  have hall : ∀ a, a < 4 → ∀ b, b < 4 → x64ArgReg true a = x64ArgReg true b → a = b := by
    refine nat_lt4_all ?_ ?_ ?_ ?_ <;> (refine nat_lt4_all ?_ ?_ ?_ ?_ <;> decide)
  exact hall i hi j hj heq

theorem x64_arg_reg_never_rsp_or_rbp (isWin64 : Bool) (idx r : Nat)
    (h : x64ArgReg isWin64 idx = some r) : r ≠ 4 ∧ r ≠ 5 ∧ r < 16 := by
  cases isWin64 <;> unfold x64ArgReg at h
  · match idx with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp at h; subst h; omega
    | n + 6 => simp at h
  · match idx with
    | 0 | 1 | 2 | 3 => simp at h; subst h; omega
    | n + 4 => simp at h

theorem x64_arg_reg_never_forbidden_unsaved (isWin64 : Bool) (idx r : Nat)
    (h : x64ArgReg isWin64 idx = some r) :
    x64BvIsForbiddenRegSaved r isWin64 0 = false := by
  cases isWin64 <;> unfold x64ArgReg at h
  · match idx with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp at h; subst h; decide
    | n + 6 => simp at h
  · match idx with
    | 0 | 1 | 2 | 3 => simp at h; subst h; decide
    | n + 4 => simp at h

/-- Model of `backend/pipeline/jit_pal.taut` W^X linear-typestate code memory (`Writable -> Executable -> Released`). -/
inductive JitCodePageState where
  | writable
  | executable
  | released
  deriving DecidableEq, Repr

def jitCanWrite : JitCodePageState → Bool
  | .writable => true
  | _ => false

def jitCanExec : JitCodePageState → Bool
  | .executable => true
  | _ => false

def jitSealTransition : JitCodePageState → Option JitCodePageState
  | .writable => some .executable
  | _ => none

def jitReleaseTransition : JitCodePageState → JitCodePageState
  | _ => .released

theorem pipeline_wx_transition_exclusive (s : JitCodePageState) :
    !(jitCanWrite s && jitCanExec s) ∧
    (∀ s', jitSealTransition s = some s' → jitCanWrite s = true ∧ jitCanExec s' = true ∧ jitCanWrite s' = false) ∧
    (jitCanWrite (jitReleaseTransition s) = false ∧ jitCanExec (jitReleaseTransition s) = false) := by
  cases s <;> decide

/-- Model of `tck/opt_fuzz.taut::run_opt_differential_fuzzer` report counter clamping & bounds. -/
def optFuzzEffectiveCount (count : Int) : Int := if count > 0 then count else 60
def optFuzzStepConfigs (configs : Int) : Int := if configs ≤ 2999997 then configs + 3 else configs

theorem tck_opt_fuzz_report_bounds (count configs : Int)
    (hlim : optFuzzEffectiveCount count ≤ 1000000)
    (hc0 : 0 ≤ configs) (hc1 : configs ≤ 3000000) :
    1 ≤ optFuzzEffectiveCount count ∧ optFuzzEffectiveCount count ≤ 1000000 ∧
    0 ≤ optFuzzStepConfigs configs ∧ optFuzzStepConfigs configs ≤ 3000000 := by
  unfold optFuzzEffectiveCount optFuzzStepConfigs at *
  split at hlim <;> split <;> omega

end KovaWave3VerifyLinkProofs
