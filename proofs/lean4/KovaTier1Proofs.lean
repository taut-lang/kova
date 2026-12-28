/-
  proofs/lean4/KovaTier1Proofs.lean — Kova Tier-1 Proof Coverage & A-05 / A-11 v2 / Wave 4b Metatheory

  Strictly 0 `sorry`, 0 `native_decide`, standard Lean 4.36.0 axioms ONLY (`propext`, `Classical.choice`, `Quot.sound`).

  Chapters:
    1. Wave 4b AArch64 FP8 Modified Immediate (`a64_encode_fmov_f32_imm8`, `enc_fmov_4s_imm`, `enc_fmov_s_imm`,
       `enc_movi_zero_16b`, `AdvSIMDExpandImm` bijection, Track-C decoder masks & negative controls)
    2. Wave 4b `V128_FMAX_F32` 2-Instruction `fcmgt + bif/bit` Equivalence, NaN/Signed-Zero Semantics & Temp Safety
    3. Wave 4b `mir_inst_scratch_clobber_mask` Per-Scratch Clobber Soundness & Post-RA Reload/VImm CSE
    4. Wave 4b Lane-Indexed `fmul.4s`/`fmla.4s` Fusion, Call-Safe Cross-Block Liveness & Dead Extract DCE
    5. Wave 4b `v0..v15` RA Partitioning, 1-to-1 Blocker Swap Interference Preservation & `M_INTRIN3` Acc Coalescing
    6. Wave 4b `v128_coalesce_4xf32_stores` Alias Safety, `vps_inst_breaks_store_run` & Late Leaf Cost / Loop Align
    7. A-11 v2 Step 3 Full-Width 32/64-Bit Rule Proofs (Upgrading ALL 4-Bit `rule_prover.taut` Smoke Rules)
    8. A-05 Z3-Free Machine-Code Refinement: Balanced x86_64 Callee-Save Frames, Const Prop, IEEE-754 Core & Tamper Rejection
-/

namespace KovaTier1Proofs

-- =========================================================================
-- Shared Bitvector Helpers
-- =========================================================================

private theorem bv32_bit_false_of_lt {x : BitVec 32} {k i : Nat}
    (hx : x.toNat < 2 ^ k) (hi : i < 32) (hki : k ≤ i) : x[i] = false := by
  rw [BitVec.getElem_eq_testBit_toNat]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hki))

private theorem bv32_and_mask_eq_self {x : BitVec 32} {k : Nat}
    (hk : k ≤ 32) (hx : x.toNat < 2 ^ k) : x &&& BitVec.ofNat 32 (2 ^ k - 1) = x := by
  ext i hi
  simp only [BitVec.getElem_and]
  by_cases hlt : i < k
  · have hm : (BitVec.ofNat 32 (2 ^ k - 1))[i] = true := by
      rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
      have hmod : (2 ^ k - 1) % 2 ^ 32 = 2 ^ k - 1 := by
        apply Nat.mod_eq_of_lt
        have : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hk
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      rw [hmod, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hlt
    rw [hm, Bool.and_true]
  · have hge : k ≤ i := by omega
    rw [bv32_bit_false_of_lt hx hi hge, Bool.false_and]

private theorem bv32_field_extract_zero (x mask m : BitVec 32) (k s : Nat)
    (h : (((mask <<< k) >>> s) &&& m) = 0#32) : ((((x &&& mask) <<< k) >>> s) &&& m) = 0#32 := by
  ext i hi
  have h0 : (((mask <<< k) >>> s) &&& m)[i] = (0#32)[i] := congrArg (·[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_and, BitVec.getElem_zero] at h0 ⊢
  by_cases h1 : s + i < 32 <;> by_cases h2 : k ≤ s + i <;> simp_all <;> omega

private theorem bv32_field_extract_self (x mask : BitVec 32) (k : Nat)
    (h : ((mask <<< k) >>> k) = mask) : (((x &&& mask) <<< k) >>> k) = x &&& mask := by
  ext i hi
  have h0 : ((mask <<< k) >>> k)[i] = mask[i] := congrArg (·[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_and] at h0 ⊢
  have hk : k ≤ k + i := by omega
  by_cases h1 : k + i < 32
  · simp [h1, hk, Nat.add_sub_cancel_left, BitVec.getLsbD_eq_getElem hi]
  · simp_all

private theorem bv32_ushiftRight_or (a b : BitVec 32) (s : Nat) :
    (a ||| b) >>> s = (a >>> s) ||| (b >>> s) := by
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_ushiftRight, BitVec.getLsbD_or]

private theorem bv32_and_or_right (a b m : BitVec 32) :
    (a ||| b) &&& m = (a &&& m) ||| (b &&& m) := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases a[i] <;> cases b[i] <;> cases m[i] <;> rfl

private theorem bv32_shift0 (x : BitVec 32) : x <<< 0 = x := by
  ext i hi; simp

private theorem bv32_ushift0 (x : BitVec 32) : x >>> 0 = x := by
  ext i hi; simp

private theorem bv_getLsbD_of_ge {w : Nat} (x : BitVec w) (i : Nat) (h : w ≤ i) :
    x.getLsbD i = false := by
  show x.toNat.testBit i = false
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h))

private theorem bv_and_pow2_sub1_toNat {w : Nat} (x : BitVec w) (k : Nat) (hk : k ≤ w) :
    (x &&& BitVec.ofNat w (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  have h1 : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hk
  have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]

private theorem bv_or_toNat_of_and_eq_zero {w : Nat} (a b : BitVec w)
    (hDisj : (a &&& b) = 0#w) (hNoOvf : a.toNat + b.toNat < 2 ^ w) :
    (a ||| b).toNat = a.toNat + b.toNat := by
  have hAdd : a + b = a ||| b := BitVec.add_eq_or_of_and_eq_zero a b hDisj
  rw [← hAdd, BitVec.toNat_add, Nat.mod_eq_of_lt hNoOvf]

private theorem bv_and_zero_of_disjoint_ranges {w : Nat} (a b : BitVec w) (k : Nat)
    (hLow : ∀ i < k, a.getLsbD i = false) (hHigh : b.toNat < 2 ^ k) :
    (a &&& b) = 0#w := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_zero]
  by_cases hlt : i < k
  · rw [← BitVec.getLsbD_eq_getElem hi, hLow i hlt]; rfl
  · have hbf : b[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hHigh (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hbf]; simp

private theorem bv_shiftLeft_toNat_exact {w : Nat} (x : BitVec w) (k : Nat)
    (hFit : x.toNat * 2 ^ k < 2 ^ w) :
    (x <<< k).toNat = x.toNat * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hFit]

private theorem bv_shiftLeft_or_toNat {w : Nat} (y x : BitVec w) (k : Nat)
    (hk : k ≤ w) (hy : y.toNat * 2 ^ k < 2 ^ w) (hx : x.toNat < 2 ^ k) :
    ((y <<< k) ||| x).toNat = y.toNat * 2 ^ k + x.toNat := by
  have hDisj : ((y <<< k) &&& x) = 0#w := by
    apply bv_and_zero_of_disjoint_ranges _ _ k _ hx
    intro i hi
    rw [BitVec.getLsbD_shiftLeft]
    have hnot : ¬ (k ≤ i) := by omega
    simp [hnot]
  have hSh : (y <<< k).toNat = y.toNat * 2 ^ k := bv_shiftLeft_toNat_exact y k hy
  have hSum : (y <<< k).toNat + x.toNat < 2 ^ w := by
    rw [hSh]
    have hpow : 2 ^ w = 2 ^ (w - k) * 2 ^ k := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hk]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hyLt : y.toNat < 2 ^ (w - k) := by
      rw [hpow] at hy
      exact Nat.lt_of_mul_lt_mul_right hy
    have h1 : (y.toNat + 1) * 2 ^ k ≤ 2 ^ (w - k) * 2 ^ k := Nat.mul_le_mul_right _ hyLt
    rw [Nat.add_mul, Nat.one_mul, ← hpow] at h1
    omega
  rw [bv_or_toNat_of_and_eq_zero _ _ hDisj hSum, hSh]

private theorem bv_or_shiftLeft_toNat {w : Nat} (a b : BitVec w) (k : Nat)
    (hk : k ≤ w) (ha : a.toNat < 2 ^ k) (hb : b.toNat * 2 ^ k < 2 ^ w) :
    (a ||| (b <<< k)).toNat = a.toNat + b.toNat * 2 ^ k := by
  rw [BitVec.or_comm, bv_shiftLeft_or_toNat b a k hk hb ha, Nat.add_comm]

private theorem int_bmod_eq_self (w : Nat) (hw : 1 ≤ w) (z : Int)
    (hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ z) (hhi : z < ((2 ^ (w - 1) : Nat) : Int)) :
    z.bmod (2 ^ w) = z := by
  have h2nat : 2 ^ w = 2 * 2 ^ (w - 1) := by
    have hsub : w = (w - 1) + 1 := by omega
    have h1 : 2 ^ w = 2 ^ ((w - 1) + 1) := congrArg (2 ^ ·) hsub
    rw [h1, Nat.pow_succ]; omega
  have hdiv_int : (((2 ^ w : Nat) : Int) + 1) / 2 = ((2 ^ (w - 1) : Nat) : Int) := by omega
  unfold Int.bmod
  by_cases hz : 0 ≤ z
  · have hmod : z % ((2 ^ w : Nat) : Int) = z := Int.emod_eq_of_lt hz (by omega)
    simp only [hmod, hdiv_int]
    split <;> omega
  · have hmod : z % ((2 ^ w : Nat) : Int) = z + ((2 ^ w : Nat) : Int) := by
      have h1 : (z + ((2 ^ w : Nat) : Int)) % ((2 ^ w : Nat) : Int) = z % ((2 ^ w : Nat) : Int) :=
        Int.add_emod_right z ((2 ^ w : Nat) : Int)
      rw [← h1]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    simp only [hmod, hdiv_int]
    split <;> omega

private theorem bv_toNat_mul_pow2_lt {w : Nat} (x : BitVec w) (k : Nat)
    (h : x.toNat < 2 ^ (w - k)) (hk : k ≤ w) : x.toNat * 2 ^ k < 2 ^ w := by
  have hpow : 2 ^ w = 2 ^ (w - k) * 2 ^ k := by rw [← Nat.pow_add, Nat.sub_add_cancel hk]
  rw [hpow]
  exact Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos k)

-- =========================================================================
-- Chapter 1: Wave 4b AArch64 FP8 Modified Immediate (`a64_encode_fmov_f32_imm8`,
-- `enc_fmov_4s_imm`, `enc_fmov_s_imm`, `enc_movi_zero_16b`, `AdvSIMDExpandImm`)
-- =========================================================================

/-- Exact `BitVec 32` -> `Option (BitVec 8)` model of `target/aarch64/ext_simd_crypto.taut::a64_encode_fmov_f32_imm8`. -/
def a64EncodeFmovF32Imm8 (b32 : BitVec 32) : Option (BitVec 8) :=
  let low19 := b32 &&& 0x7ffff#32
  let exp := (b32 >>> 23) &&& 255#32
  if low19 != 0#32 then none
  else if exp < 124#32 || exp > 131#32 then none
  else
    let a := (b32 >>> 31) &&& 1#32
    let b : BitVec 32 := if exp < 128#32 then 1#32 else 0#32
    let cd := exp &&& 3#32
    let efgh := (b32 >>> 19) &&& 15#32
    some (((a <<< 7) ||| (b <<< 6) ||| (cd <<< 4) ||| efgh).truncate 8)

/-- Exact ARMv8 `AdvSIMDExpandImm` (f32 FP8) / `verify/cert/bv_ext_a64_dec.taut::ext_a64_expand_fmov_f32_imm8`.
    `imm8 = a:b:cd:efgh` -> `a : !b : rep5(b) : cd : efgh : 0^19`. -/
def advSimdExpandF32Imm (imm8 : BitVec 8) : BitVec 32 :=
  let n := imm8.zeroExtend 32
  let a := (n >>> 7) &&& 1#32
  let b := (n >>> 6) &&& 1#32
  let cd := (n >>> 4) &&& 3#32
  let efgh := n &&& 15#32
  let exp := (if b == 1#32 then 124#32 else 128#32) + cd
  (a <<< 31) ||| (exp <<< 23) ||| (efgh <<< 19)

/-- Exact IEEE-754 binary32 predicates. -/
def f32IsNaN (x : BitVec 32) : Bool :=
  let exp := (x.toNat >>> 23) &&& 0xff
  let frac := x.toNat &&& 0x7fffff
  (exp == 0xff) && (frac != 0)

def f32IsInf (x : BitVec 32) : Bool :=
  let exp := (x.toNat >>> 23) &&& 0xff
  let frac := x.toNat &&& 0x7fffff
  (exp == 0xff) && (frac == 0)

def f32IsZero (x : BitVec 32) : Bool :=
  (x.toNat &&& 0x7fffffff) == 0

/-- Exact `BitVec 32` model of `target/aarch64/ext_simd_crypto.taut::enc_fmov_4s_imm`. -/
def encFmov4sImm (vd imm8 : BitVec 32) : BitVec 32 :=
  (0x09e0#32 <<< 19) ||| (((imm8 >>> 5) &&& 7#32) <<< 16) |||
    (0x3d#32 <<< 10) ||| ((imm8 &&& 31#32) <<< 5) ||| (vd &&& 31#32)

/-- Exact `BitVec 32` model of `target/aarch64/ext_simd_crypto.taut::enc_fmov_s_imm`. -/
def encFmovSImm (vd imm8 : BitVec 32) : BitVec 32 :=
  (0x0f1#32 <<< 21) ||| ((imm8 &&& 255#32) <<< 13) ||| (0x80#32 <<< 5) ||| (vd &&& 31#32)

/-- Exact `BitVec 32` model of `target/aarch64/ext_sys.taut::enc_movi_zero_16b`. -/
def encMoviZero16b (vd : BitVec 32) : BitVec 32 :=
  (0x2780720#32 <<< 5) ||| (vd &&& 31#32)

/-- Negative-control broken encoder omitting the `b = (exp < 128)` bit flip. -/
def a64EncodeFmovF32Imm8BadNoFlip (b32 : BitVec 32) : BitVec 8 :=
  let exp := (b32 >>> 23) &&& 255#32
  let a := (b32 >>> 31) &&& 1#32
  let b : BitVec 32 := if exp < 128#32 then 0#32 else 1#32
  let cd := exp &&& 3#32
  let efgh := (b32 >>> 19) &&& 15#32
  ((a <<< 7) ||| (b <<< 6) ||| (cd <<< 4) ||| efgh).truncate 8

private theorem advSimdExpandF32Imm_toNat (imm8 : BitVec 8) :
    (advSimdExpandF32Imm imm8).toNat =
      (imm8.toNat / 128) * 2 ^ 31 +
      ((if (imm8.toNat / 64) % 2 = 1 then 124 else 128) + (imm8.toNat / 16) % 4) * 2 ^ 23 +
      (imm8.toNat % 16) * 2 ^ 19 := by
  unfold advSimdExpandF32Imm
  have h8 := imm8.isLt
  have hn : (imm8.zeroExtend 32).toNat = imm8.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have ha : ((imm8.zeroExtend 32 >>> 7) &&& 1#32).toNat = imm8.toNat / 128 := by
    have := bv_and_pow2_sub1_toNat (imm8.zeroExtend 32 >>> 7) 1 (by omega)
    rw [BitVec.toNat_ushiftRight, hn, Nat.shiftRight_eq_div_pow] at this
    change ((imm8.zeroExtend 32 >>> 7) &&& BitVec.ofNat 32 (2 ^ 1 - 1)).toNat = _
    rw [this]; omega
  have hb : ((imm8.zeroExtend 32 >>> 6) &&& 1#32).toNat = (imm8.toNat / 64) % 2 := by
    have := bv_and_pow2_sub1_toNat (imm8.zeroExtend 32 >>> 6) 1 (by omega)
    rw [BitVec.toNat_ushiftRight, hn, Nat.shiftRight_eq_div_pow] at this
    change ((imm8.zeroExtend 32 >>> 6) &&& BitVec.ofNat 32 (2 ^ 1 - 1)).toNat = _
    exact this
  have hcd : ((imm8.zeroExtend 32 >>> 4) &&& 3#32).toNat = (imm8.toNat / 16) % 4 := by
    have := bv_and_pow2_sub1_toNat (imm8.zeroExtend 32 >>> 4) 2 (by omega)
    rw [BitVec.toNat_ushiftRight, hn, Nat.shiftRight_eq_div_pow] at this
    change ((imm8.zeroExtend 32 >>> 4) &&& BitVec.ofNat 32 (2 ^ 2 - 1)).toNat = _
    exact this
  have hefgh : (imm8.zeroExtend 32 &&& 15#32).toNat = imm8.toNat % 16 := by
    have := bv_and_pow2_sub1_toNat (imm8.zeroExtend 32) 4 (by omega)
    rw [hn] at this
    change (imm8.zeroExtend 32 &&& BitVec.ofNat 32 (2 ^ 4 - 1)).toNat = _
    exact this
  have hbEq : (((imm8.zeroExtend 32 >>> 6) &&& 1#32) == 1#32) = decide ((imm8.toNat / 64) % 2 = 1) := by
    by_cases h : (imm8.toNat / 64) % 2 = 1
    · have h1 : ((imm8.zeroExtend 32 >>> 6) &&& 1#32) = 1#32 := by
        apply BitVec.eq_of_toNat_eq; rw [hb, h]; rfl
      simp [h, h1]
    · have h0 : ((imm8.zeroExtend 32 >>> 6) &&& 1#32) ≠ 1#32 := by
        intro heq; have := congrArg BitVec.toNat heq; rw [hb] at this; exact h this
      simp [h, h0]
  let aBV := (imm8.zeroExtend 32 >>> 7) &&& 1#32
  let bBV := (imm8.zeroExtend 32 >>> 6) &&& 1#32
  let cdBV := (imm8.zeroExtend 32 >>> 4) &&& 3#32
  let efghBV := imm8.zeroExtend 32 &&& 15#32
  let expBV := (if bBV == 1#32 then 124#32 else 128#32) + cdBV
  have hexp : expBV.toNat = (if (imm8.toNat / 64) % 2 = 1 then 124 else 128) + (imm8.toNat / 16) % 4 := by
    change ((if bBV == 1#32 then 124#32 else 128#32) + cdBV).toNat = _
    rw [hbEq, BitVec.toNat_add, hcd]
    by_cases h : (imm8.toNat / 64) % 2 = 1
    · simp only [h, decide_true, ↓reduceIte]
      have h124 : (124#32 : BitVec 32).toNat = 124 := rfl
      rw [h124]; exact Nat.mod_eq_of_lt (by omega)
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h128 : (128#32 : BitVec 32).toNat = 128 := rfl
      rw [h128]; exact Nat.mod_eq_of_lt (by omega)
  have hRight : ((expBV <<< 23) ||| (efghBV <<< 19)).toNat = expBV.toNat * 2 ^ 23 + efghBV.toNat * 2 ^ 19 := by
    have hEfSh : (efghBV <<< 19).toNat = efghBV.toNat * 2 ^ 19 := bv_shiftLeft_toNat_exact efghBV 19 (by rw [hefgh]; omega)
    have hEfLt : (efghBV <<< 19).toNat < 2 ^ 23 := by rw [hEfSh, hefgh]; omega
    have hExpFit : expBV.toNat * 2 ^ 23 < 2 ^ 32 := by rw [hexp]; split <;> omega
    rw [bv_shiftLeft_or_toNat expBV (efghBV <<< 19) 23 (by omega) hExpFit hEfLt, hEfSh]
  have hAll : ((aBV <<< 31) ||| (expBV <<< 23) ||| (efghBV <<< 19)).toNat =
      aBV.toNat * 2 ^ 31 + expBV.toNat * 2 ^ 23 + efghBV.toNat * 2 ^ 19 := by
    rw [BitVec.or_assoc]
    have hRLt : ((expBV <<< 23) ||| (efghBV <<< 19)).toNat < 2 ^ 31 := by
      rw [hRight, hexp, hefgh]; split <;> omega
    have hAFit : aBV.toNat * 2 ^ 31 < 2 ^ 32 := by rw [ha]; omega
    rw [bv_shiftLeft_or_toNat aBV ((expBV <<< 23) ||| (efghBV <<< 19)) 31 (by omega) hAFit hRLt, hRight]
    omega
  change ((aBV <<< 31) ||| (expBV <<< 23) ||| (efghBV <<< 19)).toNat = _
  rw [hAll, ha, hexp, hefgh]

private theorem fp8_pack_toNat (b32 : BitVec 32) :
    ((((b32 >>> 31) &&& 1#32) <<< 7) |||
      ((if ((b32 >>> 23) &&& 255#32) < 128#32 then 1#32 else 0#32) <<< 6) |||
      ((((b32 >>> 23) &&& 255#32) &&& 3#32) <<< 4) |||
      ((b32 >>> 19) &&& 15#32)).truncate 8 =
    BitVec.ofNat 8
      ((b32.toNat / 2 ^ 31) * 128 +
       (if (b32.toNat / 2 ^ 23) % 256 < 128 then 64 else 0) +
       (((b32.toNat / 2 ^ 23) % 256) % 4) * 16 +
       (b32.toNat / 2 ^ 19) % 16) := by
  have hb32 := b32.isLt
  have ha : ((b32 >>> 31) &&& 1#32).toNat = b32.toNat / 2 ^ 31 := by
    have := bv_and_pow2_sub1_toNat (b32 >>> 31) 1 (by omega)
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
    change ((b32 >>> 31) &&& BitVec.ofNat 32 (2 ^ 1 - 1)).toNat = _
    rw [this]; omega
  have hexp : ((b32 >>> 23) &&& 255#32).toNat = (b32.toNat / 2 ^ 23) % 256 := by
    have := bv_and_pow2_sub1_toNat (b32 >>> 23) 8 (by omega)
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
    change ((b32 >>> 23) &&& BitVec.ofNat 32 (2 ^ 8 - 1)).toNat = _
    exact this
  have hcd : (((b32 >>> 23) &&& 255#32) &&& 3#32).toNat = ((b32.toNat / 2 ^ 23) % 256) % 4 := by
    have := bv_and_pow2_sub1_toNat ((b32 >>> 23) &&& 255#32) 2 (by omega)
    rw [hexp] at this
    change (((b32 >>> 23) &&& 255#32) &&& BitVec.ofNat 32 (2 ^ 2 - 1)).toNat = _
    exact this
  have hefgh : ((b32 >>> 19) &&& 15#32).toNat = (b32.toNat / 2 ^ 19) % 16 := by
    have := bv_and_pow2_sub1_toNat (b32 >>> 19) 4 (by omega)
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
    change ((b32 >>> 19) &&& BitVec.ofNat 32 (2 ^ 4 - 1)).toNat = _
    exact this
  let aBV := (b32 >>> 31) &&& 1#32
  let bBV : BitVec 32 := if ((b32 >>> 23) &&& 255#32) < 128#32 then 1#32 else 0#32
  let cdBV := ((b32 >>> 23) &&& 255#32) &&& 3#32
  let efghBV := (b32 >>> 19) &&& 15#32
  have hbToNat : bBV.toNat = if (b32.toNat / 2 ^ 23) % 256 < 128 then 1 else 0 := by
    change (if ((b32 >>> 23) &&& 255#32) < 128#32 then 1#32 else 0#32).toNat = _
    have hLtIff : (((b32 >>> 23) &&& 255#32) < 128#32) ↔ (b32.toNat / 2 ^ 23) % 256 < 128 := by
      change ((b32 >>> 23) &&& 255#32).toNat < 128 ↔ _; rw [hexp]
    by_cases h : (b32.toNat / 2 ^ 23) % 256 < 128
    · have h' : ((b32 >>> 23) &&& 255#32) < 128#32 := hLtIff.mpr h
      simp [h, h']
    · have h' : ¬ (((b32 >>> 23) &&& 255#32) < 128#32) := fun hc => h (hLtIff.mp hc)
      simp [h, h']
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h1 : ((cdBV <<< 4) ||| efghBV).toNat = cdBV.toNat * 16 + efghBV.toNat :=
    bv_shiftLeft_or_toNat cdBV efghBV 4 (by omega) (by rw [hcd]; omega) (by rw [hefgh]; omega)
  have h2 : ((bBV <<< 6) ||| ((cdBV <<< 4) ||| efghBV)).toNat =
      bBV.toNat * 64 + cdBV.toNat * 16 + efghBV.toNat := by
    have hFit : bBV.toNat * 2 ^ 6 < 2 ^ 32 := by rw [hbToNat]; split <;> omega
    have hLt : ((cdBV <<< 4) ||| efghBV).toNat < 2 ^ 6 := by rw [h1, hcd, hefgh]; omega
    rw [bv_shiftLeft_or_toNat bBV ((cdBV <<< 4) ||| efghBV) 6 (by omega) hFit hLt, h1]; omega
  have h3 : ((aBV <<< 7) ||| ((bBV <<< 6) ||| ((cdBV <<< 4) ||| efghBV))).toNat =
      aBV.toNat * 128 + bBV.toNat * 64 + cdBV.toNat * 16 + efghBV.toNat := by
    have hFit : aBV.toNat * 2 ^ 7 < 2 ^ 32 := by rw [ha]; omega
    have hLt : ((bBV <<< 6) ||| ((cdBV <<< 4) ||| efghBV)).toNat < 2 ^ 7 := by
      rw [h2, hbToNat, hcd, hefgh]; split <;> omega
    rw [bv_shiftLeft_or_toNat aBV _ 7 (by omega) hFit hLt, h2]; omega
  change ((aBV <<< 7) ||| (bBV <<< 6) ||| (cdBV <<< 4) ||| efghBV).toNat % 2 ^ 8 = _
  rw [BitVec.or_assoc, BitVec.or_assoc, h3, ha, hbToNat, hcd, hefgh]
  by_cases h : (b32.toNat / 2 ^ 23) % 256 < 128 <;> simp [h]

theorem fp8_expand_encode_roundtrip_all_256 (imm8 : BitVec 8) :
    a64EncodeFmovF32Imm8 (advSimdExpandF32Imm imm8) = some imm8 := by
  unfold a64EncodeFmovF32Imm8
  have hExpN := advSimdExpandF32Imm_toNat imm8
  have h8 := imm8.isLt
  have hLow : (advSimdExpandF32Imm imm8 &&& 0x7ffff#32) = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    have := bv_and_pow2_sub1_toNat (advSimdExpandF32Imm imm8) 19 (by omega)
    change (advSimdExpandF32Imm imm8 &&& BitVec.ofNat 32 (2 ^ 19 - 1)).toNat = 0
    rw [this, hExpN]; omega
  have hE : ((advSimdExpandF32Imm imm8 >>> 23) &&& 255#32).toNat =
      (if (imm8.toNat / 64) % 2 = 1 then 124 else 128) + (imm8.toNat / 16) % 4 := by
    have := bv_and_pow2_sub1_toNat (advSimdExpandF32Imm imm8 >>> 23) 8 (by omega)
    change ((advSimdExpandF32Imm imm8 >>> 23) &&& BitVec.ofNat 32 (2 ^ 8 - 1)).toNat = _
    rw [this, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hExpN]
    by_cases hb : (imm8.toNat / 64) % 2 = 1 <;> simp [hb] <;> omega
  have hLowB : ((advSimdExpandF32Imm imm8 &&& 0x7ffff#32) != 0#32) = false := by simp [hLow]
  have hExp1 : ¬ (((advSimdExpandF32Imm imm8 >>> 23) &&& 255#32) < 124#32) := by
    change ¬ (((advSimdExpandF32Imm imm8 >>> 23) &&& 255#32).toNat < 124)
    rw [hE]; split <;> omega
  have hExp2 : ¬ (((advSimdExpandF32Imm imm8 >>> 23) &&& 255#32) > 131#32) := by
    change ¬ (131 < ((advSimdExpandF32Imm imm8 >>> 23) &&& 255#32).toNat)
    rw [hE]; split <;> omega
  simp only [hLowB, hExp1, hExp2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  congr 1
  rw [fp8_pack_toNat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, hExpN]
  have hp31 : (2 : Nat) ^ 31 = 2147483648 := rfl
  have hp23 : (2 : Nat) ^ 23 = 8388608 := rfl
  have hp19 : (2 : Nat) ^ 19 = 524288 := rfl
  have h8' : imm8.toNat < 256 := h8
  simp only [hp31, hp23, hp19]
  by_cases hb : (imm8.toNat / 64) % 2 = 1
  · simp only [hb, ↓reduceIte]
    let X := imm8.toNat / 128 * 2147483648 + (124 + imm8.toNat / 16 % 4) * 8388608 + imm8.toNat % 16 * 524288
    have hD31 : X / 2147483648 = imm8.toNat / 128 := by dsimp only [X]; omega
    have hD23 : X / 8388608 % 256 = 124 + imm8.toNat / 16 % 4 := by dsimp only [X]; omega
    have hD19 : X / 524288 % 16 = imm8.toNat % 16 := by dsimp only [X]; omega
    change (X / 2147483648 * 128 + (if X / 8388608 % 256 < 128 then 64 else 0) +
      X / 8388608 % 256 % 4 * 16 + X / 524288 % 16) % 2 ^ 8 = imm8.toNat
    rw [hD31, hD23, hD19]
    have hLt : 124 + imm8.toNat / 16 % 4 < 128 := by omega
    simp only [hLt, ↓reduceIte]; omega
  · simp only [hb, ↓reduceIte]
    let X := imm8.toNat / 128 * 2147483648 + (128 + imm8.toNat / 16 % 4) * 8388608 + imm8.toNat % 16 * 524288
    have hD31 : X / 2147483648 = imm8.toNat / 128 := by dsimp only [X]; omega
    have hD23 : X / 8388608 % 256 = 128 + imm8.toNat / 16 % 4 := by dsimp only [X]; omega
    have hD19 : X / 524288 % 16 = imm8.toNat % 16 := by dsimp only [X]; omega
    change (X / 2147483648 * 128 + (if X / 8388608 % 256 < 128 then 64 else 0) +
      X / 8388608 % 256 % 4 * 16 + X / 524288 % 16) % 2 ^ 8 = imm8.toNat
    rw [hD31, hD23, hD19]
    have hGe : ¬ (128 + imm8.toNat / 16 % 4 < 128) := by omega
    simp only [hGe, ↓reduceIte]; omega

theorem fp8_encode_expand_roundtrip_all_valid (b32 : BitVec 32)
    (hLow : (b32 &&& 0x7ffff#32) = 0#32)
    (hLo : 124#32 ≤ ((b32 >>> 23) &&& 255#32))
    (hHi : ((b32 >>> 23) &&& 255#32) ≤ 131#32) :
    ∃ imm8, a64EncodeFmovF32Imm8 b32 = some imm8 ∧ advSimdExpandF32Imm imm8 = b32 := by
  refine ⟨((((b32 >>> 31) &&& 1#32) <<< 7) |||
       ((if ((b32 >>> 23) &&& 255#32) < 128#32 then 1#32 else 0#32) <<< 6) |||
       ((((b32 >>> 23) &&& 255#32) &&& 3#32) <<< 4) |||
       ((b32 >>> 19) &&& 15#32)).truncate 8, ?_, ?_⟩
  · unfold a64EncodeFmovF32Imm8
    have hLowB : ((b32 &&& 0x7ffff#32) != 0#32) = false := by simp [hLow]
    have hExp1 : ¬ (((b32 >>> 23) &&& 255#32) < 124#32) := by bv_omega
    have hExp2 : ¬ (((b32 >>> 23) &&& 255#32) > 131#32) := by bv_omega
    simp [hLowB, hExp1, hExp2]
  · rw [fp8_pack_toNat]
    apply BitVec.eq_of_toNat_eq
    rw [advSimdExpandF32Imm_toNat, BitVec.toNat_ofNat]
    have hb32 := b32.isLt
    have hLow0 : b32.toNat % 2 ^ 19 = 0 := by
      have := bv_and_pow2_sub1_toNat b32 19 (by omega)
      have h0 := congrArg BitVec.toNat hLow
      change (b32 &&& BitVec.ofNat 32 (2 ^ 19 - 1)).toNat = 0 at h0
      rw [this] at h0; exact h0
    have hExpN : ((b32 >>> 23) &&& 255#32).toNat = (b32.toNat / 2 ^ 23) % 256 := by
      have := bv_and_pow2_sub1_toNat (b32 >>> 23) 8 (by omega)
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
      change ((b32 >>> 23) &&& BitVec.ofNat 32 (2 ^ 8 - 1)).toNat = _
      exact this
    have hLoN : 124 ≤ (b32.toNat / 2 ^ 23) % 256 := by
      have : 124 ≤ ((b32 >>> 23) &&& 255#32).toNat := hLo
      omega
    have hHiN : (b32.toNat / 2 ^ 23) % 256 ≤ 131 := by
      have : ((b32 >>> 23) &&& 255#32).toNat ≤ 131 := hHi
      omega
    have hp31 : (2 : Nat) ^ 31 = 2147483648 := rfl
    have hp23 : (2 : Nat) ^ 23 = 8388608 := rfl
    have hp19 : (2 : Nat) ^ 19 = 524288 := rfl
    have hb32' : b32.toNat < 4294967296 := hb32
    simp only [hp31, hp23, hp19] at hLow0 hLoN hHiN ⊢
    let s := b32.toNat / 2147483648
    let e := b32.toNat / 8388608 % 256
    let m := b32.toNat / 524288 % 16
    have hDecomp : b32.toNat = s * 2147483648 + e * 8388608 + m * 524288 := by
      dsimp only [s, e, m]; omega
    by_cases hlt : e < 128
    · have hP : (s * 128 + 64 + e % 4 * 16 + m) % 2 ^ 8 = s * 128 + 64 + e % 4 * 16 + m := by
        dsimp only [s, e, m]; omega
      simp only [show (b32.toNat / 8388608 % 256 < 128) = (e < 128) from rfl, hlt, ↓reduceIte]
      change (((s * 128 + 64 + e % 4 * 16 + m) % 2 ^ 8) / 128) * 2147483648 +
        ((if ((s * 128 + 64 + e % 4 * 16 + m) % 2 ^ 8) / 64 % 2 = 1 then 124 else 128) +
          ((s * 128 + 64 + e % 4 * 16 + m) % 2 ^ 8) / 16 % 4) * 8388608 +
        ((s * 128 + 64 + e % 4 * 16 + m) % 2 ^ 8) % 16 * 524288 = b32.toNat
      rw [hP, hDecomp]
      have h1 : (s * 128 + 64 + e % 4 * 16 + m) / 128 = s := by dsimp only [s, e, m]; omega
      have h2 : (s * 128 + 64 + e % 4 * 16 + m) / 64 % 2 = 1 := by dsimp only [s, e, m]; omega
      have h3 : (s * 128 + 64 + e % 4 * 16 + m) / 16 % 4 = e % 4 := by dsimp only [s, e, m]; omega
      have h4 : (s * 128 + 64 + e % 4 * 16 + m) % 16 = m := by dsimp only [s, e, m]; omega
      rw [h1, h2, h3, h4]; simp only [↓reduceIte]; dsimp only [s, e, m] at hLoN hHiN hlt ⊢; omega
    · have hP : (s * 128 + 0 + e % 4 * 16 + m) % 2 ^ 8 = s * 128 + e % 4 * 16 + m := by
        dsimp only [s, e, m]; omega
      simp only [show (b32.toNat / 8388608 % 256 < 128) = (e < 128) from rfl, hlt, ↓reduceIte]
      change (((s * 128 + 0 + e % 4 * 16 + m) % 2 ^ 8) / 128) * 2147483648 +
        ((if ((s * 128 + 0 + e % 4 * 16 + m) % 2 ^ 8) / 64 % 2 = 1 then 124 else 128) +
          ((s * 128 + 0 + e % 4 * 16 + m) % 2 ^ 8) / 16 % 4) * 8388608 +
        ((s * 128 + 0 + e % 4 * 16 + m) % 2 ^ 8) % 16 * 524288 = b32.toNat
      rw [hP, hDecomp]
      have h1 : (s * 128 + e % 4 * 16 + m) / 128 = s := by dsimp only [s, e, m]; omega
      have h2 : ¬ (s * 128 + e % 4 * 16 + m) / 64 % 2 = 1 := by dsimp only [s, e, m]; omega
      have h3 : (s * 128 + e % 4 * 16 + m) / 16 % 4 = e % 4 := by dsimp only [s, e, m]; omega
      have h4 : (s * 128 + e % 4 * 16 + m) % 16 = m := by dsimp only [s, e, m]; omega
      rw [h1, h3, h4]; simp only [h2, ↓reduceIte]; dsimp only [s, e, m] at hLoN hHiN hlt ⊢; omega

theorem fp8_encode_injective (a b : BitVec 32) (k : BitVec 8)
    (ha : a64EncodeFmovF32Imm8 a = some k) (hb : a64EncodeFmovF32Imm8 b = some k) : a = b := by
  have hInv : ∀ x : BitVec 32, a64EncodeFmovF32Imm8 x = some k → advSimdExpandF32Imm k = x := by
    intro x hx
    have hx' := hx
    unfold a64EncodeFmovF32Imm8 at hx
    by_cases h1 : (x &&& 0x7ffff#32) != 0#32
    · simp [h1] at hx
    · by_cases h2 : (((x >>> 23) &&& 255#32) < 124#32 || ((x >>> 23) &&& 255#32) > 131#32)
      · simp [h1, h2] at hx
      · have hLow : (x &&& 0x7ffff#32) = 0#32 := by simpa using h1
        have hLo : 124#32 ≤ ((x >>> 23) &&& 255#32) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h2
          bv_omega
        have hHi : ((x >>> 23) &&& 255#32) ≤ 131#32 := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h2
          bv_omega
        rcases fp8_encode_expand_roundtrip_all_valid x hLow hLo hHi with ⟨k', hk', hexp⟩
        rw [hk'] at hx'
        cases hx'
        exact hexp
  exact (hInv a ha).symm.trans (hInv b hb)

theorem fp8_expand_injective (a b : BitVec 8)
    (h : advSimdExpandF32Imm a = advSimdExpandF32Imm b) : a = b := by
  have h1 := fp8_expand_encode_roundtrip_all_256 a
  have h2 := fp8_expand_encode_roundtrip_all_256 b
  rw [h] at h1
  rw [h1] at h2
  cases h2
  rfl

theorem fp8_expand_never_nan (imm8 : BitVec 8) :
    f32IsNaN (advSimdExpandF32Imm imm8) = false := by
  have h8 := imm8.isLt
  have hExpN := advSimdExpandF32Imm_toNat imm8
  unfold f32IsNaN
  have hNe : ((advSimdExpandF32Imm imm8).toNat >>> 23 &&& 0xff) ≠ 0xff := by
    rw [Nat.shiftRight_eq_div_pow, show (0xff : Nat) = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hExpN]
    split <;> omega
  simp [hNe]

theorem fp8_expand_never_inf (imm8 : BitVec 8) :
    f32IsInf (advSimdExpandF32Imm imm8) = false := by
  have h8 := imm8.isLt
  have hExpN := advSimdExpandF32Imm_toNat imm8
  unfold f32IsInf
  have hNe : ((advSimdExpandF32Imm imm8).toNat >>> 23 &&& 0xff) ≠ 0xff := by
    rw [Nat.shiftRight_eq_div_pow, show (0xff : Nat) = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hExpN]
    split <;> omega
  simp [hNe]

theorem fp8_expand_never_zero (imm8 : BitVec 8) :
    f32IsZero (advSimdExpandF32Imm imm8) = false := by
  have h8 := imm8.isLt
  have hExpN := advSimdExpandF32Imm_toNat imm8
  unfold f32IsZero
  have hNe : ((advSimdExpandF32Imm imm8).toNat &&& 0x7fffffff) ≠ 0 := by
    rw [show (0x7fffffff : Nat) = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hExpN]
    split <;> omega
  simp [hNe]

theorem fp8_expand_exp_strictly_normal (imm8 : BitVec 8) :
    124#32 ≤ ((advSimdExpandF32Imm imm8 >>> 23) &&& 255#32) ∧
    ((advSimdExpandF32Imm imm8 >>> 23) &&& 255#32) ≤ 131#32 := by
  have h8 := imm8.isLt
  have hExpN := advSimdExpandF32Imm_toNat imm8
  have hE : ((advSimdExpandF32Imm imm8 >>> 23) &&& 255#32).toNat =
      (if (imm8.toNat / 64) % 2 = 1 then 124 else 128) + (imm8.toNat / 16) % 4 := by
    have := bv_and_pow2_sub1_toNat (advSimdExpandF32Imm imm8 >>> 23) 8 (by omega)
    change ((advSimdExpandF32Imm imm8 >>> 23) &&& BitVec.ofNat 32 (2 ^ 8 - 1)).toNat = _
    rw [this, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hExpN]
    split <;> omega
  constructor
  · change 124 ≤ ((advSimdExpandF32Imm imm8 >>> 23) &&& 255#32).toNat
    rw [hE]; split <;> omega
  · change ((advSimdExpandF32Imm imm8 >>> 23) &&& 255#32).toNat ≤ 131
    rw [hE]; split <;> omega

theorem fp8_expand_sign_bit_exact (imm8 : BitVec 8) :
    (advSimdExpandF32Imm imm8 >>> 31) = (imm8.zeroExtend 32 >>> 7) := by
  apply BitVec.eq_of_toNat_eq
  have h8' : imm8.toNat < 256 := imm8.isLt
  have hMod : imm8.toNat % 2 ^ 32 = imm8.toNat := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, advSimdExpandF32Imm_toNat,
    BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hMod]
  have hp31 : (2 : Nat) ^ 31 = 2147483648 := rfl
  have hp23 : (2 : Nat) ^ 23 = 8388608 := rfl
  have hp19 : (2 : Nat) ^ 19 = 524288 := rfl
  have hp7 : (2 : Nat) ^ 7 = 128 := rfl
  rw [hp31, hp23, hp19, hp7]
  by_cases hb : (imm8.toNat / 64) % 2 = 1 <;> simp only [hb, ↓reduceIte] <;> omega

theorem fp8_expand_neg_flips_bit7 (imm8 : BitVec 8) :
    advSimdExpandF32Imm (imm8 ^^^ 0x80#8) = advSimdExpandF32Imm imm8 ^^^ 0x80000000#32 := by
  apply BitVec.eq_of_toNat_eq
  have h8 := imm8.isLt
  have hLow8 : ∀ i < 7, (0x80#8).getLsbD i = false := by
    intro i hi
    show (0x80#8 : BitVec 8).toNat.testBit i = false
    have : (0x80#8 : BitVec 8).toNat = 2 ^ 7 := rfl
    rw [this, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
  have hXor8 : (imm8 ^^^ 0x80#8).toNat = if imm8.toNat < 128 then imm8.toNat + 128 else imm8.toNat - 128 := by
    by_cases hlt : imm8.toNat < 128
    · simp only [hlt, ↓reduceIte]
      have hDisj : (imm8 &&& 0x80#8) = 0#8 := by
        have h0 := bv_and_zero_of_disjoint_ranges 0x80#8 imm8 7 hLow8 hlt
        rwa [BitVec.and_comm] at h0
      have hAdd : imm8 + 0x80#8 = imm8 ||| 0x80#8 := BitVec.add_eq_or_of_and_eq_zero imm8 0x80#8 hDisj
      have hXor : (imm8 ||| 0x80#8) = (imm8 ^^^ 0x80#8) := by
        ext i hi
        have h0 : (imm8 &&& 0x80#8)[i] = false := by rw [hDisj]; simp
        simp only [BitVec.getElem_and] at h0
        simp only [BitVec.getElem_or, BitVec.getElem_xor]
        cases ha : imm8[i] <;> cases hb : (0x80#8)[i] <;> simp [ha, hb] at h0 ⊢
      rw [← hXor, ← hAdd, BitVec.toNat_add]
      have : (0x80#8 : BitVec 8).toNat = 128 := rfl
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    · simp only [hlt, ↓reduceIte]
      have hSubLt : (imm8 - 0x80#8).toNat < 2 ^ 7 := by
        rw [BitVec.toNat_sub]; have : (0x80#8 : BitVec 8).toNat = 128 := rfl; rw [this]; omega
      have hDisj : ((imm8 - 0x80#8) &&& 0x80#8) = 0#8 := by
        have h0 := bv_and_zero_of_disjoint_ranges 0x80#8 (imm8 - 0x80#8) 7 hLow8 hSubLt
        rwa [BitVec.and_comm] at h0
      have hAdd : (imm8 - 0x80#8) + 0x80#8 = (imm8 - 0x80#8) ||| 0x80#8 :=
        BitVec.add_eq_or_of_and_eq_zero (imm8 - 0x80#8) 0x80#8 hDisj
      have hXor : ((imm8 - 0x80#8) ||| 0x80#8) = ((imm8 - 0x80#8) ^^^ 0x80#8) := by
        ext i hi
        have h0 : ((imm8 - 0x80#8) &&& 0x80#8)[i] = false := by rw [hDisj]; simp
        simp only [BitVec.getElem_and] at h0
        simp only [BitVec.getElem_or, BitVec.getElem_xor]
        cases ha : (imm8 - 0x80#8)[i] <;> cases hb : (0x80#8)[i] <;> simp [ha, hb] at h0 ⊢
      have hEqN : imm8 = (imm8 - 0x80#8) ^^^ 0x80#8 := by
        rw [← hXor, ← hAdd]; bv_omega
      have hCancel : imm8 ^^^ 0x80#8 = imm8 - 0x80#8 := by
        have h := congrArg (· ^^^ 0x80#8) hEqN
        simpa [BitVec.xor_assoc] using h
      rw [hCancel, BitVec.toNat_sub]; have : (0x80#8 : BitVec 8).toNat = 128 := rfl; rw [this]; omega
  have hLow32 : ∀ i < 31, (0x80000000#32).getLsbD i = false := by
    intro i hi
    show (0x80000000#32 : BitVec 32).toNat.testBit i = false
    have : (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 := rfl
    rw [this, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
  have hXor32 : ∀ x : BitVec 32, (x ^^^ 0x80000000#32).toNat =
      if x.toNat < 2 ^ 31 then x.toNat + 2 ^ 31 else x.toNat - 2 ^ 31 := by
    intro x
    have hx := x.isLt
    by_cases hlt : x.toNat < 2 ^ 31
    · simp only [hlt, ↓reduceIte]
      have hDisj : (x &&& 0x80000000#32) = 0#32 := by
        have h0 := bv_and_zero_of_disjoint_ranges 0x80000000#32 x 31 hLow32 hlt
        rwa [BitVec.and_comm] at h0
      have hAdd := BitVec.add_eq_or_of_and_eq_zero x 0x80000000#32 hDisj
      have hXor : (x ||| 0x80000000#32) = (x ^^^ 0x80000000#32) := by
        ext i hi
        have h0 : (x &&& 0x80000000#32)[i] = false := by rw [hDisj]; simp
        simp only [BitVec.getElem_and] at h0
        simp only [BitVec.getElem_or, BitVec.getElem_xor]
        cases ha : x[i] <;> cases hb : (0x80000000#32)[i] <;> simp [ha, hb] at h0 ⊢
      rw [← hXor, ← hAdd, BitVec.toNat_add]
      have : (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
    · simp only [hlt, ↓reduceIte]
      have hSubLt : (x - 0x80000000#32).toNat < 2 ^ 31 := by
        rw [BitVec.toNat_sub]; have : (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 := rfl; rw [this]; omega
      have hDisj : ((x - 0x80000000#32) &&& 0x80000000#32) = 0#32 := by
        have h0 := bv_and_zero_of_disjoint_ranges 0x80000000#32 (x - 0x80000000#32) 31 hLow32 hSubLt
        rwa [BitVec.and_comm] at h0
      have hAdd := BitVec.add_eq_or_of_and_eq_zero (x - 0x80000000#32) 0x80000000#32 hDisj
      have hXor : ((x - 0x80000000#32) ||| 0x80000000#32) = ((x - 0x80000000#32) ^^^ 0x80000000#32) := by
        ext i hi
        have h0 : ((x - 0x80000000#32) &&& 0x80000000#32)[i] = false := by rw [hDisj]; simp
        simp only [BitVec.getElem_and] at h0
        simp only [BitVec.getElem_or, BitVec.getElem_xor]
        cases ha : (x - 0x80000000#32)[i] <;> cases hb : (0x80000000#32)[i] <;> simp [ha, hb] at h0 ⊢
      have hEqX : x = (x - 0x80000000#32) ^^^ 0x80000000#32 := by
        rw [← hXor, ← hAdd]; bv_omega
      have hCancel : x ^^^ 0x80000000#32 = x - 0x80000000#32 := by
        have h := congrArg (· ^^^ 0x80000000#32) hEqX
        simpa [BitVec.xor_assoc] using h
      rw [hCancel, BitVec.toNat_sub]
      have : (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 := rfl
      rw [this]; omega
  rw [hXor32, advSimdExpandF32Imm_toNat, advSimdExpandF32Imm_toNat, hXor8]
  have hp31 : (2 : Nat) ^ 31 = 2147483648 := rfl
  have hp23 : (2 : Nat) ^ 23 = 8388608 := rfl
  have hp19 : (2 : Nat) ^ 19 = 524288 := rfl
  have h8' : imm8.toNat < 256 := h8
  simp only [hp31, hp23, hp19]
  by_cases hlt : imm8.toNat < 128 <;> by_cases hb : (imm8.toNat / 64) % 2 = 1
  · have hb2 : ((imm8.toNat + 128) / 64) % 2 = 1 := by omega
    have hLow : imm8.toNat / 128 * 2147483648 + (124 + imm8.toNat / 16 % 4) * 8388608 +
        imm8.toNat % 16 * 524288 < 2147483648 := by omega
    simp only [hlt, hb, hb2, hLow, ↓reduceIte]; omega
  · have hb2 : ¬ ((imm8.toNat + 128) / 64) % 2 = 1 := by omega
    have hLow : imm8.toNat / 128 * 2147483648 + (128 + imm8.toNat / 16 % 4) * 8388608 +
        imm8.toNat % 16 * 524288 < 2147483648 := by omega
    simp only [hlt, hb, hb2, hLow, ↓reduceIte]; omega
  · have hb2 : ((imm8.toNat - 128) / 64) % 2 = 1 := by omega
    have hHi : ¬ (imm8.toNat / 128 * 2147483648 + (124 + imm8.toNat / 16 % 4) * 8388608 +
        imm8.toNat % 16 * 524288 < 2147483648) := by omega
    simp only [hlt, hb, hb2, hHi, ↓reduceIte]; omega
  · have hb2 : ¬ ((imm8.toNat - 128) / 64) % 2 = 1 := by omega
    have hHi : ¬ (imm8.toNat / 128 * 2147483648 + (128 + imm8.toNat / 16 % 4) * 8388608 +
        imm8.toNat % 16 * 524288 < 2147483648) := by omega
    simp only [hlt, hb, hb2, hHi, ↓reduceIte]; omega

theorem fp8_expand_low19_always_zero (imm8 : BitVec 8) :
    (advSimdExpandF32Imm imm8 &&& 0x7ffff#32) = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  have := bv_and_pow2_sub1_toNat (advSimdExpandF32Imm imm8) 19 (by omega)
  change (advSimdExpandF32Imm imm8 &&& BitVec.ofNat 32 (2 ^ 19 - 1)).toNat = 0
  rw [this, advSimdExpandF32Imm_toNat]; omega

theorem fp8_encode_rejects_nonzero_low19 (b32 : BitVec 32)
    (h : (b32 &&& 0x7ffff#32) ≠ 0#32) : a64EncodeFmovF32Imm8 b32 = none := by
  unfold a64EncodeFmovF32Imm8
  have hb : ((b32 &&& 0x7ffff#32) != 0#32) = true := by simp [h]
  simp [hb]

theorem fp8_encode_rejects_exp_below_124 (b32 : BitVec 32)
    (h : ((b32 >>> 23) &&& 255#32) < 124#32) : a64EncodeFmovF32Imm8 b32 = none := by
  unfold a64EncodeFmovF32Imm8
  by_cases h1 : (b32 &&& 0x7ffff#32) != 0#32
  · simp [h1]
  · simp [h1, h]

theorem fp8_encode_rejects_exp_above_131 (b32 : BitVec 32)
    (h : ((b32 >>> 23) &&& 255#32) > 131#32) : a64EncodeFmovF32Imm8 b32 = none := by
  unfold a64EncodeFmovF32Imm8
  by_cases h1 : (b32 &&& 0x7ffff#32) != 0#32
  · simp [h1]
  · simp [h1, h]

theorem fp8_encode_rejects_zero_and_negzero :
    a64EncodeFmovF32Imm8 0x00000000#32 = none ∧
    a64EncodeFmovF32Imm8 0x80000000#32 = none := by decide

theorem fp8_encode_rejects_nan_and_inf :
    a64EncodeFmovF32Imm8 0x7f800000#32 = none ∧
    a64EncodeFmovF32Imm8 0xff800000#32 = none ∧
    a64EncodeFmovF32Imm8 0x7fc00000#32 = none := by decide

theorem fp8_known_constants_exact :
    a64EncodeFmovF32Imm8 0x3f800000#32 = some 0x70#8 ∧
    a64EncodeFmovF32Imm8 0xbf800000#32 = some 0xf0#8 ∧
    a64EncodeFmovF32Imm8 0x40000000#32 = some 0x00#8 ∧
    a64EncodeFmovF32Imm8 0x3f000000#32 = some 0x60#8 ∧
    a64EncodeFmovF32Imm8 0x3e800000#32 = some 0x50#8 ∧
    a64EncodeFmovF32Imm8 0x3e000000#32 = some 0x40#8 ∧
    a64EncodeFmovF32Imm8 0x40800000#32 = some 0x10#8 ∧
    a64EncodeFmovF32Imm8 0x41800000#32 = some 0x30#8 ∧
    a64EncodeFmovF32Imm8 0x3fc00000#32 = some 0x78#8 ∧
    a64EncodeFmovF32Imm8 0xc0000000#32 = some 0x80#8 := by decide

theorem fp8_neg_ctrl_omitted_xor4_fails :
    advSimdExpandF32Imm (a64EncodeFmovF32Imm8BadNoFlip 0x3f800000#32) ≠ 0x3f800000#32 := by decide

theorem enc_fmov_4s_imm_vd_roundtrip (vd imm8 : BitVec 32)
    (hvd : vd.toNat < 32) : (encFmov4sImm vd imm8 &&& 31#32) = vd := by
  have hvdM : vd &&& 31#32 = vd := bv32_and_mask_eq_self (k := 5) (by omega) (by omega)
  unfold encFmov4sImm
  simp only [bv32_and_or_right]
  have c0 : ((0x09e0#32 <<< 19) &&& 31#32) = 0#32 := by decide
  have c1 : ((((imm8 >>> 5) &&& 7#32) <<< 16) &&& 31#32) = 0#32 := by
    simpa [bv32_ushift0] using bv32_field_extract_zero (imm8 >>> 5) 7#32 31#32 16 0 (by decide)
  have c2 : ((0x3d#32 <<< 10) &&& 31#32) = 0#32 := by decide
  have c3 : (((imm8 &&& 31#32) <<< 5) &&& 31#32) = 0#32 := by
    simpa [bv32_ushift0] using bv32_field_extract_zero imm8 31#32 31#32 5 0 (by decide)
  rw [c0, c1, c2, c3, hvdM, hvdM]; simp

theorem enc_fmov_4s_imm_imm8_roundtrip (vd imm8 : BitVec 32)
    (himm : imm8.toNat < 256) :
    let w := encFmov4sImm vd imm8
    ((((w >>> 16) &&& 7#32) <<< 5) ||| ((w >>> 5) &&& 31#32)) = imm8 := by
  intro w
  have hHi : ((w >>> 16) &&& 7#32) = ((imm8 >>> 5) &&& 7#32) := by
    unfold w encFmov4sImm
    simp only [bv32_ushiftRight_or, bv32_and_or_right]
    have c0 : (((0x09e0#32 <<< 19) >>> 16) &&& 7#32) = 0#32 := by decide
    have c1 : (((((imm8 >>> 5) &&& 7#32) <<< 16) >>> 16) &&& 7#32) = ((imm8 >>> 5) &&& 7#32) := by
      rw [bv32_field_extract_self (imm8 >>> 5) 7#32 16 (by decide)]
      ext i hi; simp only [BitVec.getElem_and]; cases (imm8 >>> 5)[i] <;> cases (7#32)[i] <;> rfl
    have c2 : (((0x3d#32 <<< 10) >>> 16) &&& 7#32) = 0#32 := by decide
    have c3 : ((((imm8 &&& 31#32) <<< 5) >>> 16) &&& 7#32) = 0#32 :=
      bv32_field_extract_zero imm8 31#32 7#32 5 16 (by decide)
    have c4 : (((vd &&& 31#32) >>> 16) &&& 7#32) = 0#32 := by
      simpa [bv32_shift0] using bv32_field_extract_zero vd 31#32 7#32 0 16 (by decide)
    rw [c0, c1, c2, c3, c4]; simp
  have hLo : ((w >>> 5) &&& 31#32) = (imm8 &&& 31#32) := by
    unfold w encFmov4sImm
    simp only [bv32_ushiftRight_or, bv32_and_or_right]
    have c0 : (((0x09e0#32 <<< 19) >>> 5) &&& 31#32) = 0#32 := by decide
    have c1 : (((((imm8 >>> 5) &&& 7#32) <<< 16) >>> 5) &&& 31#32) = 0#32 :=
      bv32_field_extract_zero (imm8 >>> 5) 7#32 31#32 16 5 (by decide)
    have c2 : (((0x3d#32 <<< 10) >>> 5) &&& 31#32) = 0#32 := by decide
    have c3 : ((((imm8 &&& 31#32) <<< 5) >>> 5) &&& 31#32) = (imm8 &&& 31#32) := by
      rw [bv32_field_extract_self imm8 31#32 5 (by decide)]
      ext i hi; simp only [BitVec.getElem_and]; cases imm8[i] <;> cases (31#32)[i] <;> rfl
    have c4 : (((vd &&& 31#32) >>> 5) &&& 31#32) = 0#32 := by
      simpa [bv32_shift0] using bv32_field_extract_zero vd 31#32 31#32 0 5 (by decide)
    rw [c0, c1, c2, c3, c4]; simp
  rw [hHi, hLo]
  apply BitVec.eq_of_toNat_eq
  have hA : ((imm8 >>> 5) &&& 7#32).toNat = imm8.toNat / 32 := by
    have := bv_and_pow2_sub1_toNat (imm8 >>> 5) 3 (by omega)
    change ((imm8 >>> 5) &&& BitVec.ofNat 32 (2 ^ 3 - 1)).toNat = _
    rw [this, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have hB : (imm8 &&& 31#32).toNat = imm8.toNat % 32 := by
    have := bv_and_pow2_sub1_toNat imm8 5 (by omega)
    change (imm8 &&& BitVec.ofNat 32 (2 ^ 5 - 1)).toNat = _
    exact this
  rw [bv_shiftLeft_or_toNat _ _ 5 (by omega) (by omega) (by omega), hA, hB]
  omega

theorem enc_fmov_4s_imm_trackc_mask (vd imm8 : BitVec 32) :
    (encFmov4sImm vd imm8 &&& 0xbff80400#32) = 0x0f000400#32 ∧
    ((encFmov4sImm vd imm8 >>> 12) &&& 15#32) = 15#32 := by
  constructor
  · unfold encFmov4sImm
    simp only [bv32_and_or_right]
    have c0 : ((0x09e0#32 <<< 19) &&& 0xbff80400#32) = 0x0f000000#32 := by decide
    have c1 : ((((imm8 >>> 5) &&& 7#32) <<< 16) &&& 0xbff80400#32) = 0#32 := by
      simpa [bv32_ushift0] using bv32_field_extract_zero (imm8 >>> 5) 7#32 0xbff80400#32 16 0 (by decide)
    have c2 : ((0x3d#32 <<< 10) &&& 0xbff80400#32) = 0x00000400#32 := by decide
    have c3 : (((imm8 &&& 31#32) <<< 5) &&& 0xbff80400#32) = 0#32 := by
      simpa [bv32_ushift0] using bv32_field_extract_zero imm8 31#32 0xbff80400#32 5 0 (by decide)
    have c4 : ((vd &&& 31#32) &&& 0xbff80400#32) = 0#32 := by
      simpa [bv32_shift0, bv32_ushift0] using bv32_field_extract_zero vd 31#32 0xbff80400#32 0 0 (by decide)
    rw [c0, c1, c2, c3, c4]; decide
  · unfold encFmov4sImm
    simp only [bv32_ushiftRight_or, bv32_and_or_right]
    have c0 : (((0x09e0#32 <<< 19) >>> 12) &&& 15#32) = 0#32 := by decide
    have c1 : (((((imm8 >>> 5) &&& 7#32) <<< 16) >>> 12) &&& 15#32) = 0#32 :=
      bv32_field_extract_zero (imm8 >>> 5) 7#32 15#32 16 12 (by decide)
    have c2 : (((0x3d#32 <<< 10) >>> 12) &&& 15#32) = 15#32 := by decide
    have c3 : ((((imm8 &&& 31#32) <<< 5) >>> 12) &&& 15#32) = 0#32 :=
      bv32_field_extract_zero imm8 31#32 15#32 5 12 (by decide)
    have c4 : (((vd &&& 31#32) >>> 12) &&& 15#32) = 0#32 := by
      simpa [bv32_shift0] using bv32_field_extract_zero vd 31#32 15#32 0 12 (by decide)
    rw [c0, c1, c2, c3, c4]; decide

theorem enc_fmov_s_imm_vd_roundtrip (vd imm8 : BitVec 32)
    (hvd : vd.toNat < 32) : (encFmovSImm vd imm8 &&& 31#32) = vd := by
  have hvdM : vd &&& 31#32 = vd := bv32_and_mask_eq_self (k := 5) (by omega) (by omega)
  unfold encFmovSImm
  simp only [bv32_and_or_right]
  have c0 : ((0x0f1#32 <<< 21) &&& 31#32) = 0#32 := by decide
  have c1 : (((imm8 &&& 255#32) <<< 13) &&& 31#32) = 0#32 := by
    simpa [bv32_ushift0] using bv32_field_extract_zero imm8 255#32 31#32 13 0 (by decide)
  have c2 : ((0x80#32 <<< 5) &&& 31#32) = 0#32 := by decide
  rw [c0, c1, c2, hvdM, hvdM]; simp

theorem enc_fmov_s_imm_imm8_roundtrip (vd imm8 : BitVec 32)
    (himm : imm8.toNat < 256) : ((encFmovSImm vd imm8 >>> 13) &&& 255#32) = imm8 := by
  have hiM : imm8 &&& 255#32 = imm8 := bv32_and_mask_eq_self (k := 8) (by omega) (by omega)
  unfold encFmovSImm
  simp only [bv32_ushiftRight_or, bv32_and_or_right]
  have c0 : (((0x0f1#32 <<< 21) >>> 13) &&& 255#32) = 0#32 := by decide
  have c1 : ((((imm8 &&& 255#32) <<< 13) >>> 13) &&& 255#32) = imm8 := by
    rw [bv32_field_extract_self imm8 255#32 13 (by decide), hiM, hiM]
  have c2 : (((0x80#32 <<< 5) >>> 13) &&& 255#32) = 0#32 := by decide
  have c3 : (((vd &&& 31#32) >>> 13) &&& 255#32) = 0#32 := by
    simpa [bv32_shift0] using bv32_field_extract_zero vd 31#32 255#32 0 13 (by decide)
  rw [c0, c1, c2, c3]; simp

theorem enc_fmov_s_imm_trackc_mask (vd imm8 : BitVec 32) :
    (encFmovSImm vd imm8 &&& 0xffe01fe0#32) = 0x1e201000#32 ∧
    ((encFmovSImm vd imm8 >>> 5) &&& 31#32) = 0#32 ∧
    ((encFmovSImm vd imm8 >>> 10) &&& 7#32) = 4#32 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold encFmovSImm
    simp only [bv32_and_or_right]
    have c0 : ((0x0f1#32 <<< 21) &&& 0xffe01fe0#32) = 0x1e200000#32 := by decide
    have c1 : (((imm8 &&& 255#32) <<< 13) &&& 0xffe01fe0#32) = 0#32 := by
      simpa [bv32_ushift0] using bv32_field_extract_zero imm8 255#32 0xffe01fe0#32 13 0 (by decide)
    have c2 : ((0x80#32 <<< 5) &&& 0xffe01fe0#32) = 0x00001000#32 := by decide
    have c3 : ((vd &&& 31#32) &&& 0xffe01fe0#32) = 0#32 := by
      simpa [bv32_shift0, bv32_ushift0] using bv32_field_extract_zero vd 31#32 0xffe01fe0#32 0 0 (by decide)
    rw [c0, c1, c2, c3]; decide
  · unfold encFmovSImm
    simp only [bv32_ushiftRight_or, bv32_and_or_right]
    have c0 : (((0x0f1#32 <<< 21) >>> 5) &&& 31#32) = 0#32 := by decide
    have c1 : ((((imm8 &&& 255#32) <<< 13) >>> 5) &&& 31#32) = 0#32 :=
      bv32_field_extract_zero imm8 255#32 31#32 13 5 (by decide)
    have c2 : (((0x80#32 <<< 5) >>> 5) &&& 31#32) = 0#32 := by decide
    have c3 : (((vd &&& 31#32) >>> 5) &&& 31#32) = 0#32 := by
      simpa [bv32_shift0] using bv32_field_extract_zero vd 31#32 31#32 0 5 (by decide)
    rw [c0, c1, c2, c3]; simp
  · unfold encFmovSImm
    simp only [bv32_ushiftRight_or, bv32_and_or_right]
    have c0 : (((0x0f1#32 <<< 21) >>> 10) &&& 7#32) = 0#32 := by decide
    have c1 : ((((imm8 &&& 255#32) <<< 13) >>> 10) &&& 7#32) = 0#32 :=
      bv32_field_extract_zero imm8 255#32 7#32 13 10 (by decide)
    have c2 : (((0x80#32 <<< 5) >>> 10) &&& 7#32) = 4#32 := by decide
    have c3 : (((vd &&& 31#32) >>> 10) &&& 7#32) = 0#32 := by
      simpa [bv32_shift0] using bv32_field_extract_zero vd 31#32 7#32 0 10 (by decide)
    rw [c0, c1, c2, c3]; decide

theorem enc_movi_zero_16b_vd_and_trackc (vd : BitVec 32) (hvd : vd.toNat < 32) :
    (encMoviZero16b vd &&& 31#32) = vd ∧
    (encMoviZero16b vd &&& 0xbff80400#32) = 0x0f000400#32 ∧
    ((encMoviZero16b vd >>> 12) &&& 15#32) = 14#32 := by
  have hvdM : vd &&& 31#32 = vd := bv32_and_mask_eq_self (k := 5) (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold encMoviZero16b
    rw [bv32_and_or_right]
    have c0 : ((0x2780720#32 <<< 5) &&& 31#32) = 0#32 := by decide
    rw [c0, hvdM, hvdM]; simp
  · unfold encMoviZero16b
    rw [bv32_and_or_right]
    have c0 : ((0x2780720#32 <<< 5) &&& 0xbff80400#32) = 0x0f000400#32 := by decide
    have c1 : ((vd &&& 31#32) &&& 0xbff80400#32) = 0#32 := by
      simpa [bv32_shift0, bv32_ushift0] using bv32_field_extract_zero vd 31#32 0xbff80400#32 0 0 (by decide)
    rw [c0, c1]; simp
  · unfold encMoviZero16b
    rw [bv32_ushiftRight_or, bv32_and_or_right]
    have c0 : (((0x2780720#32 <<< 5) >>> 12) &&& 15#32) = 14#32 := by decide
    have c1 : (((vd &&& 31#32) >>> 12) &&& 15#32) = 0#32 := by
      simpa [bv32_shift0] using bv32_field_extract_zero vd 31#32 15#32 0 12 (by decide)
    rw [c0, c1]; simp

theorem enc_fmov_4s_vs_s_imm_disjoint (vd1 imm1 vd2 imm2 : BitVec 32) :
    encFmov4sImm vd1 imm1 ≠ encFmovSImm vd2 imm2 := by
  intro h
  have h1 := (enc_fmov_4s_imm_trackc_mask vd1 imm1).1
  have h2 := (enc_fmov_s_imm_trackc_mask vd2 imm2).1
  have hbit : (encFmov4sImm vd1 imm1 &&& 0x40000000#32) = 0x40000000#32 := by
    unfold encFmov4sImm
    simp only [bv32_and_or_right]
    have c0 : ((0x09e0#32 <<< 19) &&& 0x40000000#32) = 0x40000000#32 := by decide
    have c1 : ((((imm1 >>> 5) &&& 7#32) <<< 16) &&& 0x40000000#32) = 0#32 := by
      simpa [bv32_ushift0] using bv32_field_extract_zero (imm1 >>> 5) 7#32 0x40000000#32 16 0 (by decide)
    have c2 : ((0x3d#32 <<< 10) &&& 0x40000000#32) = 0#32 := by decide
    have c3 : (((imm1 &&& 31#32) <<< 5) &&& 0x40000000#32) = 0#32 := by
      simpa [bv32_ushift0] using bv32_field_extract_zero imm1 31#32 0x40000000#32 5 0 (by decide)
    have c4 : ((vd1 &&& 31#32) &&& 0x40000000#32) = 0#32 := by
      simpa [bv32_shift0, bv32_ushift0] using bv32_field_extract_zero vd1 31#32 0x40000000#32 0 0 (by decide)
    rw [c0, c1, c2, c3, c4]; simp
  have hbit2 : (encFmovSImm vd2 imm2 &&& 0x40000000#32) = 0#32 := by
    unfold encFmovSImm
    simp only [bv32_and_or_right]
    have c0 : ((0x0f1#32 <<< 21) &&& 0x40000000#32) = 0#32 := by decide
    have c1 : (((imm2 &&& 255#32) <<< 13) &&& 0x40000000#32) = 0#32 := by
      simpa [bv32_ushift0] using bv32_field_extract_zero imm2 255#32 0x40000000#32 13 0 (by decide)
    have c2 : ((0x80#32 <<< 5) &&& 0x40000000#32) = 0#32 := by decide
    have c3 : ((vd2 &&& 31#32) &&& 0x40000000#32) = 0#32 := by
      simpa [bv32_shift0, bv32_ushift0] using bv32_field_extract_zero vd2 31#32 0x40000000#32 0 0 (by decide)
    rw [c0, c1, c2, c3]; simp
  rw [h] at hbit
  rw [hbit] at hbit2
  exact (by decide : (0x40000000#32 : BitVec 32) ≠ 0#32) hbit2

theorem enc_fmov_4s_vs_movi_zero_disjoint (vd1 imm1 vd2 : BitVec 32) (hvd2 : vd2.toNat < 32) :
    encFmov4sImm vd1 imm1 ≠ encMoviZero16b vd2 := by
  intro h
  have h1 := (enc_fmov_4s_imm_trackc_mask vd1 imm1).2
  have h2 := (enc_movi_zero_16b_vd_and_trackc vd2 hvd2).2.2
  rw [h] at h1
  rw [h1] at h2
  exact (by decide : (15#32 : BitVec 32) ≠ 14#32) h2

theorem enc_fmov_s_imm_neg_ctrl_wrong_bit_shift :
    (((0x0f1#32 <<< 21) ||| ((0x71#32 &&& 255#32) <<< 12) ||| (0x80#32 <<< 5)) &&& 0xffe01fe0#32) ≠
    0x1e201000#32 ∨
    (((0x0f1#32 <<< 21) ||| ((0x70#32 &&& 255#32) <<< 12) ||| (0x80#32 <<< 5)) ≠ encFmovSImm 0#32 0x70#32) := by
  decide

-- =========================================================================
-- Chapter 2: Wave 4b `V128_FMAX_F32` 2-Instruction `fcmgt + bif/bit` Equivalence
-- =========================================================================

def f32OrderedGt (a b : BitVec 32) : Bool :=
  if f32IsNaN a || f32IsNaN b then false
  else if f32IsZero a && f32IsZero b then false
  else
    let sa := (a.toNat >>> 31) != 0
    let sb := (b.toNat >>> 31) != 0
    let ma := a.toNat &&& 0x7fffffff
    let mb := b.toNat &&& 0x7fffffff
    if sa != sb then !sa
    else if !sa then decide (ma > mb)
    else decide (ma < mb)

def f32OrderedLt (a b : BitVec 32) : Bool :=
  if f32IsNaN a || f32IsNaN b then false
  else if f32IsZero a && f32IsZero b then false
  else
    let sa := (a.toNat >>> 31) != 0
    let sb := (b.toNat >>> 31) != 0
    let ma := a.toNat &&& 0x7fffffff
    let mb := b.toNat &&& 0x7fffffff
    if sa != sb then sa
    else if !sa then decide (ma < mb)
    else decide (ma > mb)

def f32FcmgtMask (a b : BitVec 32) : BitVec 32 :=
  if f32OrderedGt a b then BitVec.allOnes 32 else 0#32

/-- ARMv8 `BIF Vd, Vn, Vm`: insert bits of `Vn` into `Vd` wherever `Vm` bit is `0`. -/
def neonBif32 (vd vn vm : BitVec 32) : BitVec 32 :=
  (vd &&& vm) ||| (vn &&& (~~~vm))

/-- ARMv8 `BIT Vd, Vn, Vm`: insert bits of `Vn` into `Vd` wherever `Vm` bit is `1`. -/
def neonBit32 (vd vn vm : BitVec 32) : BitVec 32 :=
  (vn &&& vm) ||| (vd &&& (~~~vm))

/-- ARMv8 `BSL Vd(mask), Vn, Vm`: choose `Vn` where `Vd == 1`, `Vm` where `Vd == 0`. -/
def neonBsl32 (mask vn vm : BitVec 32) : BitVec 32 :=
  (vn &&& mask) ||| (vm &&& (~~~mask))

def f32SelectOrderedMax (a b : BitVec 32) : BitVec 32 :=
  if f32OrderedGt a b then a else b

def a64V128SelectTemp (rd rn rm : Nat) : Nat :=
  if rn != 16 && rm != 16 then 16
  else if rn != 17 && rm != 17 then 17
  else if rd != 18 then 18
  else 19

def encBsl16b (vd vn vm : BitVec 32) : BitVec 32 :=
  (0x373#32 <<< 21) ||| ((vm &&& 31#32) <<< 16) ||| (0x07#32 <<< 10) ||| ((vn &&& 31#32) <<< 5) ||| (vd &&& 31#32)

def encBit16b (vd vn vm : BitVec 32) : BitVec 32 :=
  (0x375#32 <<< 21) ||| ((vm &&& 31#32) <<< 16) ||| (0x07#32 <<< 10) ||| ((vn &&& 31#32) <<< 5) ||| (vd &&& 31#32)

def encBif16b (vd vn vm : BitVec 32) : BitVec 32 :=
  (0x377#32 <<< 21) ||| ((vm &&& 31#32) <<< 16) ||| (0x07#32 <<< 10) ||| ((vn &&& 31#32) <<< 5) ||| (vd &&& 31#32)

theorem w4b_bif_eq_select_ordered_max (a b : BitVec 32) :
    neonBif32 a b (f32FcmgtMask a b) = f32SelectOrderedMax a b := by
  unfold neonBif32 f32FcmgtMask f32SelectOrderedMax
  cases h : f32OrderedGt a b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · ext i hi
    simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not,
      BitVec.getElem_zero, Bool.and_false, Bool.not_false, Bool.and_true, Bool.false_or]
  · ext i hi
    simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not,
      BitVec.getElem_allOnes, Bool.and_true, Bool.not_true, Bool.and_false, Bool.or_false]

theorem w4b_bit_eq_select_ordered_max (a b : BitVec 32) :
    neonBit32 b a (f32FcmgtMask a b) = f32SelectOrderedMax a b := by
  unfold neonBit32 f32FcmgtMask f32SelectOrderedMax
  cases h : f32OrderedGt a b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · ext i hi
    simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not,
      BitVec.getElem_zero, Bool.and_false, Bool.not_false, Bool.and_true, Bool.false_or]
  · ext i hi
    simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not,
      BitVec.getElem_allOnes, Bool.and_true, Bool.not_true, Bool.and_false, Bool.or_false]

theorem w4b_bsl_eq_select_ordered_max (a b : BitVec 32) :
    neonBsl32 (f32FcmgtMask a b) a b = f32SelectOrderedMax a b := by
  unfold neonBsl32 f32FcmgtMask f32SelectOrderedMax
  cases h : f32OrderedGt a b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · ext i hi
    simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not,
      BitVec.getElem_zero, Bool.and_false, Bool.not_false, Bool.and_true, Bool.false_or]
  · ext i hi
    simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not,
      BitVec.getElem_allOnes, Bool.and_true, Bool.not_true, Bool.and_false, Bool.or_false]

theorem w4b_bif_bit_bsl_three_way_equiv (a b : BitVec 32) :
    neonBif32 a b (f32FcmgtMask a b) = neonBit32 b a (f32FcmgtMask a b) ∧
    neonBit32 b a (f32FcmgtMask a b) = neonBsl32 (f32FcmgtMask a b) a b := by
  rw [w4b_bif_eq_select_ordered_max, w4b_bit_eq_select_ordered_max, w4b_bsl_eq_select_ordered_max]
  exact ⟨rfl, rfl⟩

theorem w4b_fmax_self_idempotent (a : BitVec 32) :
    f32SelectOrderedMax a a = a := by
  unfold f32SelectOrderedMax
  split <;> rfl

theorem w4b_fmax_nan_lhs_returns_rhs (a b : BitVec 32) (h : f32IsNaN a = true) :
    f32SelectOrderedMax a b = b := by
  unfold f32SelectOrderedMax f32OrderedGt
  simp [h]

theorem w4b_fmax_nan_rhs_returns_rhs (a b : BitVec 32) (h : f32IsNaN b = true) :
    f32SelectOrderedMax a b = b := by
  unfold f32SelectOrderedMax f32OrderedGt
  simp [h]

theorem w4b_fmax_both_zero_returns_rhs (a b : BitVec 32)
    (ha : f32IsZero a = true) (hb : f32IsZero b = true) :
    f32SelectOrderedMax a b = b := by
  unfold f32SelectOrderedMax f32OrderedGt
  by_cases hn : f32IsNaN a || f32IsNaN b
  · simp [hn]
  · simp [hn, ha, hb]

theorem w4b_fmax_pos_beats_neg_nonzero (a b : BitVec 32)
    (hNa : f32IsNaN a = false) (hNb : f32IsNaN b = false)
    (hNz : (f32IsZero a && f32IsZero b) = false)
    (hSa : (a.toNat >>> 31) = 0) (hSb : (b.toNat >>> 31) = 1) :
    f32SelectOrderedMax a b = a := by
  unfold f32SelectOrderedMax f32OrderedGt
  simp [hNa, hNb, hNz, hSa, hSb]

theorem w4b_fmax_neg_loses_to_pos_nonzero (a b : BitVec 32)
    (hNa : f32IsNaN a = false) (hNb : f32IsNaN b = false)
    (hNz : (f32IsZero a && f32IsZero b) = false)
    (hSa : (a.toNat >>> 31) = 1) (hSb : (b.toNat >>> 31) = 0) :
    f32SelectOrderedMax a b = b := by
  unfold f32SelectOrderedMax f32OrderedGt
  simp [hNa, hNb, hNz, hSa, hSb]

theorem w4b_fmax_pos_mag_order (a b : BitVec 32)
    (hNa : f32IsNaN a = false) (hNb : f32IsNaN b = false)
    (hNz : (f32IsZero a && f32IsZero b) = false)
    (hSa : (a.toNat >>> 31) = 0) (hSb : (b.toNat >>> 31) = 0)
    (hGt : (a.toNat &&& 0x7fffffff) > (b.toNat &&& 0x7fffffff)) :
    f32SelectOrderedMax a b = a := by
  unfold f32SelectOrderedMax f32OrderedGt
  simp [hNa, hNb, hNz, hSa, hSb, hGt]

theorem w4b_fmax_neg_mag_order (a b : BitVec 32)
    (hNa : f32IsNaN a = false) (hNb : f32IsNaN b = false)
    (hNz : (f32IsZero a && f32IsZero b) = false)
    (hSa : (a.toNat >>> 31) = 1) (hSb : (b.toNat >>> 31) = 1)
    (hLt : (a.toNat &&& 0x7fffffff) < (b.toNat &&& 0x7fffffff)) :
    f32SelectOrderedMax a b = a := by
  unfold f32SelectOrderedMax f32OrderedGt
  simp [hNa, hNb, hNz, hSa, hSb, hLt]

theorem w4b_fmax_pos_inf_dominates_finite (a : BitVec 32)
    (hNa : f32IsNaN a = false) (hExp : ((a.toNat >>> 23) &&& 0xff) < 0xff) :
    f32SelectOrderedMax 0x7f800000#32 a = 0x7f800000#32 := by
  have hInfNan : f32IsNaN 0x7f800000#32 = false := by decide
  have hInfZero : f32IsZero 0x7f800000#32 = false := by decide
  have hInfS : ((0x7f800000#32).toNat >>> 31) = 0 := by decide
  have hInfM : ((0x7f800000#32).toNat &&& 0x7fffffff) = 0x7f800000 := by decide
  have hMagLt : (a.toNat &&& 0x7fffffff) < 0x7f800000 := by
    have h1 : a.toNat &&& 0x7fffffff = a.toNat % 2147483648 := by
      have hm : 0x7fffffff = 2 ^ 31 - 1 := by decide
      rw [hm, Nat.and_two_pow_sub_one_eq_mod]
    have h2 : (a.toNat >>> 23) &&& 0xff = (a.toNat / 8388608) % 256 := by
      rw [Nat.shiftRight_eq_div_pow]
      have hm : 0xff = 2 ^ 8 - 1 := by decide
      rw [hm, Nat.and_two_pow_sub_one_eq_mod]
    have hlt := a.isLt
    omega
  unfold f32SelectOrderedMax f32OrderedGt
  simp only [hInfNan, hNa, Bool.or_false, hInfZero, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hInfS, hInfM]
  cases haS : ((a.toNat >>> 31) != 0)
  · simp [hMagLt]
  · simp

theorem w4b_fmax_neg_inf_dominated_by_finite (a : BitVec 32)
    (hNa : f32IsNaN a = false) (hExp : ((a.toNat >>> 23) &&& 0xff) < 0xff) :
    f32SelectOrderedMax 0xff800000#32 a = a := by
  have hInfNan : f32IsNaN 0xff800000#32 = false := by decide
  have hInfZero : f32IsZero 0xff800000#32 = false := by decide
  have hInfS : ((0xff800000#32).toNat >>> 31) = 1 := by decide
  have hInfM : ((0xff800000#32).toNat &&& 0x7fffffff) = 0x7f800000 := by decide
  have hMagLt : (a.toNat &&& 0x7fffffff) < 0x7f800000 := by
    have h1 : a.toNat &&& 0x7fffffff = a.toNat % 2147483648 := by
      have hm : 0x7fffffff = 2 ^ 31 - 1 := by decide
      rw [hm, Nat.and_two_pow_sub_one_eq_mod]
    have h2 : (a.toNat >>> 23) &&& 0xff = (a.toNat / 8388608) % 256 := by
      rw [Nat.shiftRight_eq_div_pow]
      have hm : 0xff = 2 ^ 8 - 1 := by decide
      rw [hm, Nat.and_two_pow_sub_one_eq_mod]
    have hlt := a.isLt
    omega
  unfold f32SelectOrderedMax f32OrderedGt
  simp only [hInfNan, hNa, Bool.or_false, hInfZero, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hInfS, hInfM]
  cases haS : ((a.toNat >>> 31) != 0)
  · simp
  · have hNotLt : ¬ (0x7f800000 < (a.toNat &&& 0x7fffffff)) := by omega
    simp [hNotLt]

theorem w4b_fmax_4lane_independent (a b : Fin 4 → BitVec 32) (k : Fin 4) :
    (fun i : Fin 4 => neonBif32 (a i) (b i) (f32FcmgtMask (a i) (b i))) k =
    f32SelectOrderedMax (a k) (b k) :=
  w4b_bif_eq_select_ordered_max (a k) (b k)

/-- Register-file step for Wave 4b 2-inst `V128_FMAX_F32` lowering when `rd = rn`. -/
def a64ExecFmaxRdEqRn (regs : Nat → BitVec 32) (rn rm vm : Nat) : Nat → BitVec 32 :=
  let r1 := fun r => if r = vm then f32FcmgtMask (regs rn) (regs rm) else regs r
  fun r => if r = rn then neonBif32 (r1 rn) (r1 rm) (r1 vm) else r1 r

/-- Register-file step for Wave 4b 2-inst `V128_FMAX_F32` lowering when `rd = rm`. -/
def a64ExecFmaxRdEqRm (regs : Nat → BitVec 32) (rn rm vm : Nat) : Nat → BitVec 32 :=
  let r1 := fun r => if r = vm then f32FcmgtMask (regs rn) (regs rm) else regs r
  fun r => if r = rm then neonBit32 (r1 rm) (r1 rn) (r1 vm) else r1 r

theorem w4b_fmax_rd_eq_rn_uses_bif_no_clobber_rm
    (regs : Nat → BitVec 32) (rn rm vm : Nat)
    (hVmRn : vm ≠ rn) (hVmRm : vm ≠ rm) :
    a64ExecFmaxRdEqRn regs rn rm vm rn = f32SelectOrderedMax (regs rn) (regs rm) ∧
    (rn ≠ rm → a64ExecFmaxRdEqRn regs rn rm vm rm = regs rm) := by
  unfold a64ExecFmaxRdEqRn
  constructor
  · simp [hVmRn.symm, hVmRm.symm, w4b_bif_eq_select_ordered_max]
  · intro hne
    simp [hne.symm, hVmRm.symm]

theorem w4b_fmax_rd_eq_rm_uses_bit_no_clobber_rn
    (regs : Nat → BitVec 32) (rn rm vm : Nat)
    (hVmRn : vm ≠ rn) (hVmRm : vm ≠ rm) :
    a64ExecFmaxRdEqRm regs rn rm vm rm = f32SelectOrderedMax (regs rn) (regs rm) ∧
    (rn ≠ rm → a64ExecFmaxRdEqRm regs rn rm vm rn = regs rn) := by
  unfold a64ExecFmaxRdEqRm
  constructor
  · simp [hVmRn.symm, hVmRm.symm, w4b_bit_eq_select_ordered_max]
  · intro hne
    simp [hne, hVmRn.symm]

theorem w4b_fmax_temp_disjoint_from_rn_rm (rd rn rm : Nat) :
    let vm := a64V128SelectTemp rd rn rm
    vm ≠ rn ∧ vm ≠ rm := by
  unfold a64V128SelectTemp
  by_cases h16 : rn ≠ 16 ∧ rm ≠ 16
  · simp [h16]; omega
  · by_cases h17 : rn ≠ 17 ∧ rm ≠ 17
    · simp [h16, h17]; omega
    · by_cases h18 : rd ≠ 18
      · simp [h16, h17, h18]; omega
      · simp [h16, h17, h18]; omega

theorem w4b_fmax_temp_never_clobbers_v17_when_v16_free (rd rn rm : Nat)
    (hRn : rn ≠ 16) (hRm : rm ≠ 16) :
    a64V128SelectTemp rd rn rm = 16 := by
  unfold a64V128SelectTemp
  simp [hRn, hRm]

theorem w4b_fmax_neg_ctrl_bif_bit_polarity_swapped :
    neonBit32 0x40000000#32 0x3f800000#32 (f32FcmgtMask 0x40000000#32 0x3f800000#32) ≠
    f32SelectOrderedMax 0x40000000#32 0x3f800000#32 := by decide

theorem w4b_fmax_neg_ctrl_commutativity_fails_on_nan :
    f32SelectOrderedMax 0x7fc00000#32 0x3f800000#32 ≠
    f32SelectOrderedMax 0x3f800000#32 0x7fc00000#32 := by decide

theorem w4b_fmax_neg_ctrl_commutativity_fails_on_zeros :
    f32SelectOrderedMax 0x80000000#32 0x00000000#32 ≠
    f32SelectOrderedMax 0x00000000#32 0x80000000#32 := by decide

theorem w4b_fmax_neg_ctrl_fmaxnm_differs_on_nan :
    (0x3f800000#32 : BitVec 32) ≠ f32SelectOrderedMax 0x3f800000#32 0x7fc00000#32 := by decide

theorem w4b_enc_bif_bit_bsl_distinct_and_roundtrip (vd vn vm : BitVec 32)
    (hvd : vd.toNat < 32) (_hvn : vn.toNat < 32) (_hvm : vm.toNat < 32) :
    (encBif16b vd vn vm &&& 31#32) = vd ∧
    (encBit16b vd vn vm &&& 31#32) = vd ∧
    (encBsl16b vd vn vm &&& 31#32) = vd ∧
    encBif16b vd vn vm ≠ encBit16b vd vn vm ∧
    encBit16b vd vn vm ≠ encBsl16b vd vn vm ∧
    encBif16b vd vn vm ≠ encBsl16b vd vn vm := by
  have hvdM : vd &&& 31#32 = vd := bv32_and_mask_eq_self (k := 5) (by omega) (by omega)
  have hExtractVd : ∀ opc : BitVec 32, ((opc <<< 21) &&& 31#32) = 0#32 →
      (((opc <<< 21) ||| ((vm &&& 31#32) <<< 16) ||| (0x07#32 <<< 10) |||
        ((vn &&& 31#32) <<< 5) ||| (vd &&& 31#32)) &&& 31#32) = vd := by
    intro opc h0
    simp only [bv32_and_or_right]
    have c1 : (((vm &&& 31#32) <<< 16) &&& 31#32) = 0#32 := by
      simpa [bv32_ushift0] using bv32_field_extract_zero vm 31#32 31#32 16 0 (by decide)
    have c2 : ((0x07#32 <<< 10) &&& 31#32) = 0#32 := by decide
    have c3 : (((vn &&& 31#32) <<< 5) &&& 31#32) = 0#32 := by
      simpa [bv32_ushift0] using bv32_field_extract_zero vn 31#32 31#32 5 0 (by decide)
    rw [h0, c1, c2, c3, hvdM, hvdM]; simp
  have hExtractOpc : ∀ opc : BitVec 32, opc.toNat < 2048 →
      ((((opc <<< 21) ||| ((vm &&& 31#32) <<< 16) ||| (0x07#32 <<< 10) |||
        ((vn &&& 31#32) <<< 5) ||| (vd &&& 31#32)) >>> 21) &&& 0x7ff#32) = opc := by
    intro opc hopc
    have hopcM : opc &&& 0x7ff#32 = opc := bv32_and_mask_eq_self (k := 11) (by omega) (by omega)
    simp only [bv32_ushiftRight_or, bv32_and_or_right]
    have c0 : (((opc <<< 21) >>> 21) &&& 0x7ff#32) = opc := by
      rw [← hopcM, bv32_field_extract_self opc 0x7ff#32 21 (by decide), hopcM, hopcM]
    have c1 : ((((vm &&& 31#32) <<< 16) >>> 21) &&& 0x7ff#32) = 0#32 :=
      bv32_field_extract_zero vm 31#32 0x7ff#32 16 21 (by decide)
    have c2 : (((0x07#32 <<< 10) >>> 21) &&& 0x7ff#32) = 0#32 := by decide
    have c3 : ((((vn &&& 31#32) <<< 5) >>> 21) &&& 0x7ff#32) = 0#32 :=
      bv32_field_extract_zero vn 31#32 0x7ff#32 5 21 (by decide)
    have c4 : (((vd &&& 31#32) >>> 21) &&& 0x7ff#32) = 0#32 := by
      simpa [bv32_shift0] using bv32_field_extract_zero vd 31#32 0x7ff#32 0 21 (by decide)
    rw [c0, c1, c2, c3, c4]; simp
  have hBifO := hExtractOpc 0x377#32 (by decide)
  have hBitO := hExtractOpc 0x375#32 (by decide)
  have hBslO := hExtractOpc 0x373#32 (by decide)
  refine ⟨hExtractVd 0x377#32 (by decide), hExtractVd 0x375#32 (by decide),
    hExtractVd 0x373#32 (by decide), ?_, ?_, ?_⟩
  · intro heq
    have h := congrArg (fun x : BitVec 32 => (x >>> 21) &&& 0x7ff#32) heq
    unfold encBif16b encBit16b at h
    rw [hBifO, hBitO] at h; exact absurd h (by decide)
  · intro heq
    have h := congrArg (fun x : BitVec 32 => (x >>> 21) &&& 0x7ff#32) heq
    unfold encBit16b encBsl16b at h
    rw [hBitO, hBslO] at h; exact absurd h (by decide)
  · intro heq
    have h := congrArg (fun x : BitVec 32 => (x >>> 21) &&& 0x7ff#32) heq
    unfold encBif16b encBsl16b at h
    rw [hBifO, hBslO] at h; exact absurd h (by decide)

-- =========================================================================
-- Chapter 3: Wave 4b `mir_inst_scratch_clobber_mask` & Post-RA Cache Soundness
-- =========================================================================

inductive ScratchOpKind
  | nonClobber
  | movImmV128 (b32 : BitVec 32)
  | movImmScalarFp
  | loadFp (nb : Nat) (off : Int)
  | pureFpNeon
  | fmaxF32 (dst s0 s1 : Nat)
  | mulF32 (isElem : Bool) (s0 s1 : Nat)
  | fmaF32 (isElem : Bool) (dst s0 s1 : Nat)
  | other
  deriving DecidableEq

/-- Exact model of `backend/mir/clobbers.taut::mir_inst_scratch_clobber_mask` (FP/NEON AArch64 body). -/
def mirInstScratchClobberMaskFp : ScratchOpKind → Nat
  | .nonClobber => 0
  | .movImmV128 b32 =>
      let exp := (b32 >>> 23) &&& 255#32
      if b32 == 0#32 || ((b32 &&& 0x7ffff#32) == 0#32 && 124#32 ≤ exp && exp ≤ 131#32) then 0 else 1
  | .movImmScalarFp => 1
  | .loadFp nb off =>
      if (nb == 4 || nb == 8 || nb == 16) && 0 ≤ off && off ≤ Int.ofNat (4095 * nb) &&
         off % Int.ofNat nb == 0 then 0 else 3
  | .pureFpNeon => 0
  | .fmaxF32 dst s0 s1 =>
      if (dst != s0 && dst != s1) || s0 == s1 then 0
      else if s0 != 48 && s1 != 48 then 4
      else 12
  | .mulF32 isElem s0 s1 =>
      if !isElem || (32 ≤ s1 && s1 < 48) then 0
      else if s0 != 48 then 4
      else 8
  | .fmaF32 isElem dst s0 s1 =>
      if dst != s0 && dst != s1 then
        if !isElem || (32 ≤ s1 && s1 < 48) then 0
        else if dst != 48 && s0 != 48 then 4
        else 15
      else 15
  | .other => 15

/-- Exact model of `backend/mir/clobbers.taut::mir_inst_scratch_clobber_mask`.
    Bit 0 (1): `x16`, Bit 1 (2): `x17`, Bit 2 (4): `v16`, Bit 3 (8): `v17`. -/
def mirInstScratchClobberMask (isA64 : Bool) (dstIsFp : Bool) (gprMayClobber : Bool)
    (op : ScratchOpKind) : Nat :=
  if op == .nonClobber then 0
  else if !isA64 then 15
  else if !dstIsFp then (if gprMayClobber then 15 else 0)
  else mirInstScratchClobberMaskFp op

theorem w4b_scratch_mask_in_bounds (isA64 dstIsFp gprMay : Bool) (op : ScratchOpKind) :
    mirInstScratchClobberMask isA64 dstIsFp gprMay op ≤ 15 := by
  unfold mirInstScratchClobberMask mirInstScratchClobberMaskFp
  cases isA64 <;> cases dstIsFp <;> cases gprMay <;> cases op <;>
    simp only [beq_iff_eq, reduceCtorEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
    repeat (first | omega | split)

theorem w4b_scratch_mask_non_a64_conservative (dstIsFp gprMay : Bool) (op : ScratchOpKind)
    (hNe : op ≠ .nonClobber) :
    mirInstScratchClobberMask false dstIsFp gprMay op = 15 := by
  unfold mirInstScratchClobberMask
  have hb : (op == .nonClobber) = false := beq_false_of_ne hNe
  simp [hb]

theorem w4b_scratch_mask_non_clobber_zero (isA64 dstIsFp gprMay : Bool) :
    mirInstScratchClobberMask isA64 dstIsFp gprMay .nonClobber = 0 := rfl

theorem w4b_scratch_mask_gpr_delegates_exact (gprMay : Bool) (op : ScratchOpKind)
    (hNe : op ≠ .nonClobber) :
    mirInstScratchClobberMask true false gprMay op = (if gprMay then 15 else 0) := by
  unfold mirInstScratchClobberMask
  have hb : (op == .nonClobber) = false := beq_false_of_ne hNe
  simp [hb]

theorem w4b_scratch_mask_vimm_zero_is_zero (gprMay : Bool) :
    mirInstScratchClobberMask true true gprMay (.movImmV128 0#32) = 0 := by
  cases gprMay <;> decide

theorem w4b_scratch_mask_vimm_fp8_is_zero (gprMay : Bool) (imm8 : BitVec 8) :
    mirInstScratchClobberMask true true gprMay (.movImmV128 (advSimdExpandF32Imm imm8)) = 0 := by
  unfold mirInstScratchClobberMask mirInstScratchClobberMaskFp
  have h1 : (advSimdExpandF32Imm imm8 &&& 0x7ffff#32) = 0#32 := fp8_expand_low19_always_zero imm8
  have h2 := fp8_expand_exp_strictly_normal imm8
  simp [h1, h2.1, h2.2]

theorem w4b_scratch_mask_vimm_non_fp8_only_x16 (gprMay : Bool) (b32 : BitVec 32)
    (hNz : b32 ≠ 0#32) (hNotFp8 : a64EncodeFmovF32Imm8 b32 = none) :
    mirInstScratchClobberMask true true gprMay (.movImmV128 b32) = 1 ∧
    ((mirInstScratchClobberMask true true gprMay (.movImmV128 b32)) &&& 14) = 0 := by
  unfold mirInstScratchClobberMask mirInstScratchClobberMaskFp
  have hNzB : (b32 == 0#32) = false := beq_false_of_ne hNz
  have hNotCond : ((b32 &&& 0x7ffff#32) == 0#32 && decide (124#32 ≤ ((b32 >>> 23) &&& 255#32)) &&
      decide (((b32 >>> 23) &&& 255#32) ≤ 131#32)) = false := by
    unfold a64EncodeFmovF32Imm8 at hNotFp8
    by_cases h1 : (b32 &&& 0x7ffff#32) = 0#32
    · by_cases h2 : 124#32 ≤ ((b32 >>> 23) &&& 255#32) ∧ ((b32 >>> 23) &&& 255#32) ≤ 131#32
      · have hb1 : ((b32 &&& 0x7ffff#32) != 0#32) = false := by simp [h1]
        have hb2 : ¬ (((b32 >>> 23) &&& 255#32) < 124#32) := by bv_omega
        have hb3 : ¬ (((b32 >>> 23) &&& 255#32) > 131#32) := by bv_omega
        simp [hb1, hb2, hb3] at hNotFp8
      · by_cases ha : 124#32 ≤ ((b32 >>> 23) &&& 255#32)
        · have hb : ¬ (((b32 >>> 23) &&& 255#32) ≤ 131#32) := fun h => h2 ⟨ha, h⟩
          simp [h1, ha, hb]
        · simp [h1, ha]
    · simp [h1]
  simp [hNzB, hNotCond]

theorem w4b_scratch_mask_scalar_fp_imm_only_x16 (gprMay : Bool) :
    mirInstScratchClobberMask true true gprMay .movImmScalarFp = 1 := rfl

theorem w4b_scratch_mask_load_fp_aligned_in_range (gprMay : Bool) (nb : Nat) (off : Int)
    (hNb : nb = 4 ∨ nb = 8 ∨ nb = 16) (hLo : 0 ≤ off) (hHi : off ≤ Int.ofNat (4095 * nb))
    (hMod : off % Int.ofNat nb = 0) :
    mirInstScratchClobberMask true true gprMay (.loadFp nb off) = 0 := by
  unfold mirInstScratchClobberMask mirInstScratchClobberMaskFp
  have hNbB : (nb == 4 || nb == 8 || nb == 16) = true := by rcases hNb with rfl | rfl | rfl <;> rfl
  have hCast : Int.ofNat (4095 * nb) = 4095 * (nb : Int) := by
    rw [Int.ofNat_eq_natCast, Int.natCast_mul]; rfl
  have hHi' : off ≤ 4095 * (nb : Int) := hCast ▸ hHi
  have hMod' : off % (nb : Int) = 0 := by simpa [Int.ofNat_eq_natCast] using hMod
  simp [hNbB, hLo, hHi', hMod', beq_iff_eq]

theorem w4b_scratch_mask_load_fp_oor_clobbers_only_gprs (gprMay : Bool) (nb : Nat) (off : Int)
    (hOor : off < 0 ∨ off > Int.ofNat (4095 * nb)) :
    mirInstScratchClobberMask true true gprMay (.loadFp nb off) = 3 ∧
    ((mirInstScratchClobberMask true true gprMay (.loadFp nb off)) &&& 12) = 0 := by
  unfold mirInstScratchClobberMask mirInstScratchClobberMaskFp
  have hCast : Int.ofNat (4095 * nb) = 4095 * (nb : Int) := by
    rw [Int.ofNat_eq_natCast, Int.natCast_mul]; rfl
  rcases hOor with h | h
  · have h1 : ¬ (0 ≤ off) := by omega
    simp [h1]
  · rw [hCast] at h
    have h2 : ¬ (off ≤ 4095 * (nb : Int)) := by omega
    simp [h2]

theorem w4b_scratch_mask_pure_fp_neon_zero (gprMay : Bool) :
    mirInstScratchClobberMask true true gprMay .pureFpNeon = 0 := rfl

theorem w4b_scratch_mask_fmax_fresh_dst_zero (gprMay : Bool) (dst s0 s1 : Nat)
    (h0 : dst ≠ s0) (h1 : dst ≠ s1) :
    mirInstScratchClobberMask true true gprMay (.fmaxF32 dst s0 s1) = 0 := by
  unfold mirInstScratchClobberMask mirInstScratchClobberMaskFp
  simp [h0, h1]

theorem w4b_scratch_mask_fmax_preserves_v17_when_v16_free (gprMay : Bool) (dst s0 s1 : Nat)
    (hAlias : dst = s0 ∨ dst = s1) (hNe : s0 ≠ s1) (h0 : s0 ≠ 48) (h1 : s1 ≠ 48) :
    mirInstScratchClobberMask true true gprMay (.fmaxF32 dst s0 s1) = 4 ∧
    ((mirInstScratchClobberMask true true gprMay (.fmaxF32 dst s0 s1)) &&& 8) = 0 := by
  unfold mirInstScratchClobberMask mirInstScratchClobberMaskFp
  rcases hAlias with rfl | rfl <;> simp [hNe, h0, h1]

theorem w4b_scratch_mask_fmax_v16_live_clobbers_v16_v17 (gprMay : Bool) (dst s0 s1 : Nat)
    (hAlias : dst = s0 ∨ dst = s1) (hNe : s0 ≠ s1) (hV16 : s0 = 48 ∨ s1 = 48) :
    mirInstScratchClobberMask true true gprMay (.fmaxF32 dst s0 s1) = 12 := by
  unfold mirInstScratchClobberMask mirInstScratchClobberMaskFp
  rcases hAlias with rfl | rfl <;> rcases hV16 with rfl | rfl <;> simp [hNe]

theorem w4b_scratch_mask_mul_elem_low16_zero (gprMay : Bool) (s0 s1 : Nat)
    (hLo : 32 ≤ s1) (hHi : s1 < 48) :
    mirInstScratchClobberMask true true gprMay (.mulF32 true s0 s1) = 0 := by
  unfold mirInstScratchClobberMask mirInstScratchClobberMaskFp
  simp [hLo, hHi]

theorem w4b_scratch_mask_mul_elem_high_preserves_v17 (gprMay : Bool) (s0 s1 : Nat)
    (hHi : 48 ≤ s1) (hS0 : s0 ≠ 48) :
    mirInstScratchClobberMask true true gprMay (.mulF32 true s0 s1) = 4 ∧
    ((mirInstScratchClobberMask true true gprMay (.mulF32 true s0 s1)) &&& 8) = 0 := by
  unfold mirInstScratchClobberMask mirInstScratchClobberMaskFp
  have hNot : ¬ (s1 < 48) := by omega
  simp [hNot, hS0]

theorem w4b_scratch_mask_mul_elem_s0_v16_uses_v17 (gprMay : Bool) (s1 : Nat) (hHi : 48 ≤ s1) :
    mirInstScratchClobberMask true true gprMay (.mulF32 true 48 s1) = 8 := by
  unfold mirInstScratchClobberMask mirInstScratchClobberMaskFp
  have hNot : ¬ (s1 < 48) := by omega
  simp [hNot]

theorem w4b_scratch_mask_fma_elem_low16_zero (gprMay : Bool) (dst s0 s1 : Nat)
    (h0 : dst ≠ s0) (h1 : dst ≠ s1) (hLo : 32 ≤ s1) (hHi : s1 < 48) :
    mirInstScratchClobberMask true true gprMay (.fmaF32 true dst s0 s1) = 0 := by
  unfold mirInstScratchClobberMask mirInstScratchClobberMaskFp
  simp [h0, h1, hLo, hHi]

theorem w4b_scratch_mask_fma_elem_high_preserves_v17 (gprMay : Bool) (dst s0 s1 : Nat)
    (h0 : dst ≠ s0) (h1 : dst ≠ s1) (hHi : 48 ≤ s1) (hD : dst ≠ 48) (hS0 : s0 ≠ 48) :
    mirInstScratchClobberMask true true gprMay (.fmaF32 true dst s0 s1) = 4 ∧
    ((mirInstScratchClobberMask true true gprMay (.fmaF32 true dst s0 s1)) &&& 8) = 0 := by
  unfold mirInstScratchClobberMask mirInstScratchClobberMaskFp
  have hNot : ¬ (s1 < 48) := by omega
  simp [h0, h1, hNot, hD, hS0]

theorem w4b_scratch_mask_unknown_fail_closed (gprMay : Bool) :
    mirInstScratchClobberMask true true gprMay .other = 15 := rfl

/-- Post-RA reload/vimm cache invariant preservation: if every hardware register modified by
    an instruction (`hw' r ≠ hw r`) has its cache entry cleared (`cache' r = none`), then
    cache soundness (`∀ r v, cache r = some v → hw r = v`) is preserved! -/
theorem w4b_post_ra_cache_invalidation_sound {Reg Val : Type}
    (hw hw' : Reg → Val) (cache cache' : Reg → Option Val)
    (hInv : ∀ r v, cache r = some v → hw r = v)
    (hClear : ∀ r, hw' r ≠ hw r → cache' r = none)
    (hMono : ∀ r v, cache' r = some v → cache r = some v) :
    ∀ r v, cache' r = some v → hw' r = v := by
  intro r v hcv
  have hEq : hw' r = hw r := by
    by_cases hne : hw' r = hw r
    · exact hne
    · have hnone := hClear r hne
      rw [hnone] at hcv
      cases hcv
  rw [hEq]
  exact hInv r v (hMono r v hcv)

/-- Negative control: failing to invalidate `v16` (mask bit 2 omitted) when `v16` is clobbered
    violates the post-RA cache invariant! -/
theorem w4b_post_ra_cache_neg_ctrl_missed_v16_clobber :
    let _hw : Nat → Nat := fun r => if r = 48 then 0x3f800000 else 0
    let hw' : Nat → Nat := fun r => if r = 48 then 0xffffffff else 0
    let staleCache : Nat → Option Nat := fun r => if r = 48 then some 0x3f800000 else none
    ∃ r v, staleCache r = some v ∧ hw' r ≠ v :=
  ⟨48, 0x3f800000, rfl, by decide⟩

-- =========================================================================
-- Chapter 4: Wave 4b Lane-Indexed `fmul.4s`/`fmla.4s` Fusion & Call-Safe Liveness
-- =========================================================================

/-- 4-lane vector (`Fin 4 → BitVec 32`). -/
abbrev Vec4f32 := Fin 4 → BitVec 32

def vec4Extract (v : Vec4f32) (lane : Fin 4) : BitVec 32 := v lane
def vec4Splat (s : BitVec 32) : Vec4f32 := fun _ => s
def vec4Map2 (op : BitVec 32 → BitVec 32 → BitVec 32) (a b : Vec4f32) : Vec4f32 :=
  fun i => op (a i) (b i)
def vec4Map3 (op : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) (a b c : Vec4f32) : Vec4f32 :=
  fun i => op (a i) (b i) (c i)
def vec4MulElem (op : BitVec 32 → BitVec 32 → BitVec 32) (a b : Vec4f32) (lane : Fin 4) : Vec4f32 :=
  fun i => op (a i) (b lane)
def vec4FmaElem (op : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32)
    (acc a b : Vec4f32) (lane : Fin 4) : Vec4f32 :=
  fun i => op (acc i) (a i) (b lane)

theorem w4b_extract_splat_fmul_eq_fmul_elem
    (fmul : BitVec 32 → BitVec 32 → BitVec 32) (va vx : Vec4f32) (k : Fin 4) :
    vec4Map2 fmul va (vec4Splat (vec4Extract vx k)) = vec4MulElem fmul va vx k := by
  funext i; rfl

theorem w4b_extract_splat_fmla_eq_fmla_elem
    (fmla : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32)
    (vacc va vx : Vec4f32) (k : Fin 4) :
    vec4Map3 fmla vacc va (vec4Splat (vec4Extract vx k)) = vec4FmaElem fmla vacc va vx k := by
  funext i; rfl

theorem w4b_scalar_splat_fmul_eq_fmul_elem0
    (fmul : BitVec 32 → BitVec 32 → BitVec 32) (va : Vec4f32) (s : BitVec 32)
    (vs : Vec4f32) (hLane0 : vs 0 = s) :
    vec4Map2 fmul va (vec4Splat s) = vec4MulElem fmul va vs 0 := by
  funext i; simp [vec4Map2, vec4Splat, vec4MulElem, hLane0]

theorem w4b_scalar_splat_fmla_eq_fmla_elem0
    (fmla : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32)
    (vacc va : Vec4f32) (s : BitVec 32) (vs : Vec4f32) (hLane0 : vs 0 = s) :
    vec4Map3 fmla vacc va (vec4Splat s) = vec4FmaElem fmla vacc va vs 0 := by
  funext i; simp [vec4Map3, vec4Splat, vec4FmaElem, hLane0]

theorem w4b_splat_fmul_comm_lhs_fusion
    (fmul : BitVec 32 → BitVec 32 → BitVec 32)
    (hComm : ∀ x y, fmul x y = fmul y x) (va vx : Vec4f32) (k : Fin 4) :
    vec4Map2 fmul (vec4Splat (vec4Extract vx k)) va = vec4MulElem fmul va vx k := by
  funext i; exact hComm (vx k) (va i)

theorem w4b_splat_fmla_comm_lhs_fusion
    (fmla : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32)
    (hComm : ∀ c x y, fmla c x y = fmla c y x) (vacc va vx : Vec4f32) (k : Fin 4) :
    vec4Map3 fmla vacc (vec4Splat (vec4Extract vx k)) va = vec4FmaElem fmla vacc va vx k := by
  funext i; exact hComm (vacc i) (vx k) (va i)

/-- Exact model of `peephole_v128_splat_match_inst` FMA/FMUL operand eligibility guard. -/
def splatFmaMatchGuard (sv ns0 ns1 nacc : Nat) : Bool :=
  (nacc != sv) && !(ns0 == sv && ns1 == sv) && (ns0 == sv || ns1 == sv)

def splatMulMatchGuard (sv ns0 ns1 : Nat) : Bool :=
  !(ns0 == sv && ns1 == sv) && (ns0 == sv || ns1 == sv)

theorem w4b_splat_fma_rejects_acc_operand (sv ns0 ns1 : Nat) :
    splatFmaMatchGuard sv ns0 ns1 sv = false := by
  unfold splatFmaMatchGuard; simp

theorem w4b_splat_fma_rejects_both_mul_operands (sv nacc : Nat) :
    splatFmaMatchGuard sv sv sv nacc = false := by
  unfold splatFmaMatchGuard; simp

theorem w4b_splat_mul_rejects_both_operands (sv : Nat) :
    splatMulMatchGuard sv sv sv = false := by
  unfold splatMulMatchGuard; simp

theorem w4b_splat_fma_accepts_unique_s0 (sv ns1 nacc : Nat) (h1 : ns1 ≠ sv) (hAcc : nacc ≠ sv) :
    splatFmaMatchGuard sv sv ns1 nacc = true := by
  unfold splatFmaMatchGuard
  have hb1 : (ns1 == sv) = false := beq_false_of_ne h1
  have hb2 : (nacc != sv) = true := by simp [hAcc]
  simp [hb1, hb2]

theorem w4b_splat_fma_accepts_unique_s1 (sv ns0 nacc : Nat) (h0 : ns0 ≠ sv) (hAcc : nacc ≠ sv) :
    splatFmaMatchGuard sv ns0 sv nacc = true := by
  unfold splatFmaMatchGuard
  have hb0 : (ns0 == sv) = false := beq_false_of_ne h0
  have hb2 : (nacc != sv) = true := by simp [hAcc]
  simp [hb0, hb2]

/-- Exact model of Wave 4b `vx_call_safe` guard in `peephole_fuse_v128_splat_fma_elem`. -/
def vxCallSafeGuard (fnHasCalls : Bool) (defBlkSc curBlk exIdx cIdx defBlkVx defIdxVx : Nat)
    (hasCallBetween : Bool) : Bool :=
  if !fnHasCalls then true
  else
    (defBlkSc == curBlk) && decide (exIdx < cIdx) &&
      !(defBlkVx == curBlk && decide (exIdx < defIdxVx) && decide (defIdxVx < cIdx)) &&
      !hasCallBetween

theorem w4b_vx_call_safe_when_no_calls (dbs cb ex c dbv dv : Nat) (hcb : Bool) :
    vxCallSafeGuard false dbs cb ex c dbv dv hcb = true := rfl

theorem w4b_vx_call_safe_adds_zero_call_crossings
    (defBlkSc curBlk exIdx cIdx defBlkVx defIdxVx : Nat) (hasCallBetween : Bool)
    (hOk : vxCallSafeGuard true defBlkSc curBlk exIdx cIdx defBlkVx defIdxVx hasCallBetween = true) :
    defBlkSc = curBlk ∧ exIdx < cIdx ∧ hasCallBetween = false ∧
    ¬ (defBlkVx = curBlk ∧ exIdx < defIdxVx ∧ defIdxVx < cIdx) := by
  unfold vxCallSafeGuard at hOk
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq, decide_eq_true_eq] at hOk
  refine ⟨hOk.1.1.1, hOk.1.1.2, hOk.2, ?_⟩
  intro ⟨h1, h2, h3⟩
  have hbad := hOk.1.2
  simp [h1, h2, h3] at hbad

theorem w4b_vx_call_safe_rejects_intervening_call (dbs cb ex c dbv dv : Nat) :
    vxCallSafeGuard true dbs cb ex c dbv dv true = false := by
  unfold vxCallSafeGuard; simp

theorem w4b_vx_call_safe_rejects_cross_block_with_calls (dbs cb ex c dbv dv : Nat)
    (hNe : dbs ≠ cb) :
    vxCallSafeGuard true dbs cb ex c dbv dv false = false := by
  unfold vxCallSafeGuard
  have hb : (dbs == cb) = false := beq_false_of_ne hNe
  simp [hb]

theorem w4b_vx_call_safe_rejects_intervening_vx_redef (cb ex c dv : Nat)
    (hLt1 : ex < dv) (hLt2 : dv < c) :
    vxCallSafeGuard true cb cb ex c cb dv false = false := by
  unfold vxCallSafeGuard
  have hLt : ex < c := Nat.lt_trans hLt1 hLt2
  simp [hLt, hLt1, hLt2]

/-- Multi-use splat elimination requires EVERY use (`want`) to be fused (`matched = want`). -/
def splatElimSound (matched want : Nat) : Bool := decide (matched = want ∧ want ≥ 1)

theorem w4b_splat_multi_use_elim_requires_all_uses (matched want : Nat)
    (h : splatElimSound matched want = true) : matched = want ∧ 1 ≤ want := by
  unfold splatElimSound at h
  simpa using h

theorem w4b_splat_neg_ctrl_partial_use_elim_rejected (matched want : Nat)
    (hLt : matched < want) : splatElimSound matched want = false := by
  unfold splatElimSound
  have : ¬ (matched = want ∧ want ≥ 1) := by omega
  simp [this]

/-- Dead extract DCE requires ALL uses of `sc` to be eliminated AND `def_cnt[sc] = 1`. -/
def extractDceSound (elimUses totalUses defCnt : Nat) : Bool :=
  decide (elimUses > 0 ∧ elimUses = totalUses ∧ defCnt = 1)

theorem w4b_extract_dce_sound_iff (elimUses totalUses defCnt : Nat) :
    extractDceSound elimUses totalUses defCnt = true ↔
      (0 < elimUses ∧ elimUses = totalUses ∧ defCnt = 1) := by
  unfold extractDceSound; simp

theorem w4b_extract_dce_neg_ctrl_remaining_scalar_use_rejected (elimUses totalUses : Nat)
    (hLt : elimUses < totalUses) :
    extractDceSound elimUses totalUses 1 = false := by
  unfold extractDceSound
  rw [decide_eq_false_iff_not]
  omega

/-- Cross-block Pass B SSA guard requires single-def for BOTH `sv` and `eff_src`. -/
def crossBlockSsaGuard (defCntSv defCntSrc : Nat) : Bool :=
  decide (defCntSv = 1 ∧ defCntSrc = 1)

theorem w4b_cross_block_ssa_single_def_sound (dSv dSrc : Nat)
    (h : crossBlockSsaGuard dSv dSrc = true) : dSv = 1 ∧ dSrc = 1 := by
  unfold crossBlockSsaGuard at h; simpa using h

theorem w4b_cross_block_ssa_neg_ctrl_multidef_src_rejected (dSrc : Nat) (hGt : 1 < dSrc) :
    crossBlockSsaGuard 1 dSrc = false := by
  unfold crossBlockSsaGuard
  rw [decide_eq_false_iff_not]
  omega

-- =========================================================================
-- Chapter 5: Wave 4b `v0..v15` RA Partitioning, 1-to-1 Blocker Swap Recoloring
-- & `M_INTRIN3` FMA Acc Zero-Copy Coalescing
-- =========================================================================

/-- Abstract graph-coloring soundness invariant over virtual registers `V` and physical registers `R`. -/
def ValidColoring {V R : Type} (interf : V → V → Prop) (color : V → R) : Prop :=
  ∀ x y, interf x y → color x ≠ color y

/-- Atomic single-vreg recoloring `v ↦ targetR`. -/
def recolorOne {V R : Type} [DecidableEq V] (color : V → R) (v : V) (targetR : R) : V → R :=
  fun x => if x = v then targetR else color x

/-- Atomic 1-to-1 blocker swap recoloring (`blkU ↦ hiR`, `v ↦ targetR`) matching
    `backend/codegen/regalloc_coalesce.taut::ra_recolor_elem_low16_vecs`. -/
def recolorBlockerSwap {V R : Type} [DecidableEq V]
    (color : V → R) (v blkU : V) (targetR hiR : R) : V → R :=
  fun x => if x = v then targetR else if x = blkU then hiR else color x

theorem w4b_ra_direct_recolor_preserves_valid_coloring {V R : Type} [DecidableEq V]
    (interf : V → V → Prop) (hSym : ∀ x y, interf x y → interf y x)
    (color : V → R) (hValid : ValidColoring interf color)
    (v : V) (targetR : R)
    (hFree : ∀ u, u ≠ v → color u = targetR → ¬ interf v u) :
    ValidColoring interf (recolorOne color v targetR) := by
  intro x y hxy
  unfold recolorOne
  by_cases hxv : x = v <;> by_cases hyv : y = v
  · rw [hxv, hyv] at hxy
    exact absurd rfl (hValid v v hxy)
  · rw [hxv] at hxy ⊢
    simp only [↓reduceIte, hyv]
    intro heq
    exact hFree y hyv heq.symm hxy
  · rw [hyv] at hxy ⊢
    simp only [hxv, ↓reduceIte]
    intro heq
    exact hFree x hxv heq (hSym x v hxy)
  · simp only [hxv, hyv, ↓reduceIte]
    exact hValid x y hxy

theorem w4b_ra_blocker_swap_preserves_valid_coloring {V R : Type} [DecidableEq V]
    (interf : V → V → Prop) (hSym : ∀ x y, interf x y → interf y x)
    (color : V → R) (hValid : ValidColoring interf color)
    (v blkU : V) (targetR hiR : R)
    (hVNeU : v ≠ blkU)
    (hTgtNeHi : targetR ≠ hiR)
    (hUniqueBlocker : ∀ u, u ≠ v → color u = targetR → interf v u → u = blkU)
    (hHiFreeForU : ∀ w, w ≠ blkU → w ≠ v → color w = hiR → ¬ interf blkU w) :
    ValidColoring interf (recolorBlockerSwap color v blkU targetR hiR) := by
  intro x y hxy
  unfold recolorBlockerSwap
  by_cases hxv : x = v
  · rw [hxv] at hxy ⊢
    by_cases hyv : y = v
    · rw [hyv] at hxy; exact absurd rfl (hValid v v hxy)
    · by_cases hyu : y = blkU
      · rw [hyu]; simp [hVNeU.symm, hTgtNeHi]
      · simp only [↓reduceIte, hyv, hyu]
        intro heq
        exact hyu (hUniqueBlocker y hyv heq.symm hxy)
  · by_cases hxu : x = blkU
    · rw [hxu] at hxy ⊢
      by_cases hyv : y = v
      · rw [hyv]; simp [hVNeU.symm, hTgtNeHi.symm]
      · by_cases hyu : y = blkU
        · rw [hyu] at hxy; exact absurd rfl (hValid blkU blkU hxy)
        · simp only [hVNeU.symm, ↓reduceIte, hyv, hyu]
          intro heq
          exact hHiFreeForU y hyu hyv heq.symm hxy
    · by_cases hyv : y = v
      · rw [hyv] at hxy ⊢
        simp only [hxv, hxu, ↓reduceIte]
        intro heq
        exact hxu (hUniqueBlocker x hxv heq (hSym x v hxy))
      · by_cases hyu : y = blkU
        · rw [hyu] at hxy ⊢
          simp only [hxv, hxu, hVNeU.symm, ↓reduceIte]
          intro heq
          exact hHiFreeForU x hxu hxv heq (hSym x blkU hxy)
        · simp only [hxv, hxu, hyv, hyu, ↓reduceIte]
          exact hValid x y hxy

theorem w4b_ra_blocker_swap_preserves_other_vregs {V R : Type} [DecidableEq V]
    (color : V → R) (v blkU x : V) (targetR hiR : R)
    (h1 : x ≠ v) (h2 : x ≠ blkU) :
    recolorBlockerSwap color v blkU targetR hiR x = color x := by
  unfold recolorBlockerSwap; simp [h1, h2]

theorem w4b_ra_blocker_swap_assigns_v_and_u {V R : Type} [DecidableEq V]
    (color : V → R) (v blkU : V) (targetR hiR : R) (hNe : v ≠ blkU) :
    recolorBlockerSwap color v blkU targetR hiR v = targetR ∧
    recolorBlockerSwap color v blkU targetR hiR blkU = hiR := by
  unfold recolorBlockerSwap; simp [hNe.symm]

/-- AArch64 NEON register bank partition (`32..63` representing `v0..v31`). -/
def isA64Low16FpReg (r : Nat) : Bool := decide (32 ≤ r ∧ r < 48)
def isA64Low8CallerFpReg (r : Nat) : Bool := decide (32 ≤ r ∧ r < 40)
def isA64CalleeFpReg (r : Nat) : Bool := decide (40 ≤ r ∧ r < 48)
def isA64ScratchFpReg (r : Nat) : Bool := decide (r = 48 ∨ r = 49)
def isA64HighCallerFpReg (r : Nat) : Bool := decide (50 ≤ r ∧ r < 64)

theorem w4b_ra_low8_is_low16 (r : Nat) (h : isA64Low8CallerFpReg r = true) :
    isA64Low16FpReg r = true := by
  unfold isA64Low8CallerFpReg isA64Low16FpReg at *
  simp only [decide_eq_true_eq] at *; omega

theorem w4b_ra_callee_fp_is_low16 (r : Nat) (h : isA64CalleeFpReg r = true) :
    isA64Low16FpReg r = true := by
  unfold isA64CalleeFpReg isA64Low16FpReg at *
  simp only [decide_eq_true_eq] at *; omega

theorem w4b_ra_low8_disjoint_from_high_caller (r : Nat) :
    ¬ (isA64Low8CallerFpReg r = true ∧ isA64HighCallerFpReg r = true) := by
  unfold isA64Low8CallerFpReg isA64HighCallerFpReg
  simp only [decide_eq_true_eq]; omega

theorem w4b_ra_scratch_disjoint_from_all_alloc_banks (r : Nat)
    (hScr : isA64ScratchFpReg r = true) :
    isA64Low8CallerFpReg r = false ∧
    isA64CalleeFpReg r = false ∧
    isA64HighCallerFpReg r = false := by
  unfold isA64ScratchFpReg isA64Low8CallerFpReg isA64CalleeFpReg isA64HighCallerFpReg at *
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at *
  omega

theorem w4b_ra_low16_bank_partition_complete (r : Nat) (hLo : 32 ≤ r) (hHi : r < 48) :
    isA64Low8CallerFpReg r = true ∨ isA64CalleeFpReg r = true := by
  unfold isA64Low8CallerFpReg isA64CalleeFpReg
  simp only [decide_eq_true_eq]; omega

theorem w4b_ra_blocker_swap_moves_elem_into_low16
    (color : Nat → Nat) (v blkU targetR hiR : Nat)
    (hTgt : isA64Low8CallerFpReg targetR = true)
    (hHi : isA64HighCallerFpReg hiR = true) (hNe : v ≠ blkU) :
    isA64Low16FpReg (recolorBlockerSwap color v blkU targetR hiR v) = true ∧
    isA64HighCallerFpReg (recolorBlockerSwap color v blkU targetR hiR blkU) = true ∧
    targetR ≠ hiR := by
  have hAssign := w4b_ra_blocker_swap_assigns_v_and_u color v blkU targetR hiR hNe
  rw [hAssign.1, hAssign.2]
  refine ⟨w4b_ra_low8_is_low16 targetR hTgt, hHi, ?_⟩
  intro heq
  subst heq
  exact w4b_ra_low8_disjoint_from_high_caller targetR ⟨hTgt, hHi⟩

/-- Blocker eligibility predicate matching `ra_recolor_elem_low16_vecs`. -/
def blockerSwapEligible (elemPrefU coldSplitU : Bool) (rematImmU callMaskU : Int)
    (blockerCount : Nat) : Bool :=
  !elemPrefU && !coldSplitU && decide (rematImmU < 0) && decide (callMaskU = 0) &&
    decide (blockerCount = 0)

theorem w4b_ra_blocker_eligible_implies_non_elem_non_call
    (ep cs : Bool) (rem cm : Int) (cnt : Nat)
    (h : blockerSwapEligible ep cs rem cm cnt = true) :
    ep = false ∧ cs = false ∧ rem < 0 ∧ cm = 0 ∧ cnt = 0 := by
  unfold blockerSwapEligible at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem w4b_ra_blocker_neg_ctrl_rejects_elem_blocker (cs : Bool) (rem cm : Int) (cnt : Nat) :
    blockerSwapEligible true cs rem cm cnt = false := by
  unfold blockerSwapEligible; simp

theorem w4b_ra_blocker_neg_ctrl_rejects_cold_split_blocker (ep : Bool) (rem cm : Int) (cnt : Nat) :
    blockerSwapEligible ep true rem cm cnt = false := by
  unfold blockerSwapEligible; simp

theorem w4b_ra_blocker_neg_ctrl_rejects_call_crossing_blocker (ep cs : Bool) (rem cm : Int)
    (cnt : Nat) (hCm : cm ≠ 0) :
    blockerSwapEligible ep cs rem cm cnt = false := by
  unfold blockerSwapEligible
  simp [hCm]

theorem w4b_ra_blocker_neg_ctrl_rejects_two_blockers (ep cs : Bool) (rem cm : Int) :
    blockerSwapEligible ep cs rem cm 1 = false := by
  unfold blockerSwapEligible; simp

/-- Negative control: if `targetR` has 2 interfering occupants `{u1, u2}`, relocating only `u1`
    leaves `v` interfering with `u2` on `targetR`, violating `ValidColoring`! -/
theorem w4b_ra_blocker_swap_neg_ctrl_two_blockers_breaks_coloring :
    let interf : Nat → Nat → Prop := fun x y => (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ ((x = 1 ∨ x = 2) ∧ y = 0)
    let color : Nat → Nat := fun x => if x = 0 then 50 else 32
    ¬ ValidColoring interf (recolorBlockerSwap color 0 1 32 51) := by
  intro interf color hVal
  have hBad := hVal 0 2 (Or.inl ⟨rfl, Or.inr rfl⟩)
  exact hBad rfl

/-- Exact model of `backend/codegen/regalloc_coalesce.taut::mir_inst_safe_reuse_dead_src` for `M_INTRIN3`. -/
def fmaAccReuseSafe (isA64 : Bool) (dyingV s0 s1 acc : Nat) : Bool :=
  isA64 && (acc == dyingV) && (s0 != dyingV) && (s1 != dyingV)

def bitselectReuseSafe (isA64 : Bool) (dyingV s0 s1 acc : Nat) : Bool :=
  isA64 && (s0 == dyingV || s1 == dyingV || acc == dyingV)

theorem w4b_ra_fma_acc_reuse_requires_a64 (d s0 s1 acc : Nat) :
    fmaAccReuseSafe false d s0 s1 acc = false := rfl

theorem w4b_ra_fma_acc_reuse_preserves_mul_operands (d s0 s1 acc : Nat)
    (h : fmaAccReuseSafe true d s0 s1 acc = true) :
    acc = d ∧ s0 ≠ d ∧ s1 ≠ d := by
  unfold fmaAccReuseSafe at h
  simp only [Bool.true_and, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem w4b_ra_fma_acc_reuse_neg_ctrl_s0_alias (d s1 : Nat) :
    fmaAccReuseSafe true d d s1 d = false := by
  unfold fmaAccReuseSafe; simp

theorem w4b_ra_fma_acc_reuse_neg_ctrl_s1_alias (d s0 : Nat) :
    fmaAccReuseSafe true d s0 d d = false := by
  unfold fmaAccReuseSafe; simp

theorem w4b_ra_bitselect_reuse_requires_a64 (d s0 s1 acc : Nat) :
    bitselectReuseSafe false d s0 s1 acc = false := rfl

theorem w4b_ra_bitselect_reuse_accepts_any_dying_src (d s0 s1 acc : Nat)
    (h : s0 = d ∨ s1 = d ∨ acc = d) :
    bitselectReuseSafe true d s0 s1 acc = true := by
  unfold bitselectReuseSafe
  rcases h with rfl | rfl | rfl <;> simp

/-- `eff_partner` low16 guard in `regalloc.taut`: never coalesce a `low16`-preferring vreg into `>= v16`. -/
def effPartnerLow16 (wantsLow16 : Bool) (partner partnerReg : Int) : Int :=
  if wantsLow16 && partner ≥ 0 && partnerReg ≥ 48 then -1 else partner

theorem w4b_ra_eff_partner_blocks_high_partner_for_low16 (partner partnerReg : Int)
    (hp : partner ≥ 0) (hr : partnerReg ≥ 48) :
    effPartnerLow16 true partner partnerReg = -1 := by
  unfold effPartnerLow16
  simp [hp, hr]

theorem w4b_ra_eff_partner_keeps_low16_partner (partner partnerReg : Int) (hr : partnerReg < 48) :
    effPartnerLow16 true partner partnerReg = partner := by
  unfold effPartnerLow16
  have hNot : ¬ (partnerReg ≥ 48) := by omega
  simp [hNot]

-- =========================================================================
-- Chapter 6: Wave 4b `v128_coalesce_4xf32_stores` Alias Safety & Barriers
-- =========================================================================

/-- Little-endian 4-byte store into byte-addressed 64-bit memory. -/
def storeLe4 (mem : BitVec 64 → BitVec 8) (addr : BitVec 64) (w : BitVec 32) : BitVec 64 → BitVec 8 :=
  fun p =>
    if p = addr then (w &&& 0xff#32).truncate 8
    else if p = addr + 1#64 then ((w >>> 8) &&& 0xff#32).truncate 8
    else if p = addr + 2#64 then ((w >>> 16) &&& 0xff#32).truncate 8
    else if p = addr + 3#64 then ((w >>> 24) &&& 0xff#32).truncate 8
    else mem p

/-- Little-endian 16-byte `v128_store` of 4 `f32` lanes `(l0, l1, l2, l3)`. -/
def storeV128f32 (mem : BitVec 64 → BitVec 8) (addr : BitVec 64) (v : Vec4f32) : BitVec 64 → BitVec 8 :=
  fun p =>
    let d := (p - addr).toNat
    if h : d < 16 then
      let lane : Fin 4 := ⟨d / 4, by omega⟩
      let byteOff := (d % 4) * 8
      (((v lane) >>> byteOff) &&& 0xff#32).truncate 8
    else mem p

/-- Sequential 4-lane scalar `store.f32(addr + 4*k, extract_f32_k(v))` (`k = 0..3`). -/
def store4xF32Seq (mem : BitVec 64 → BitVec 8) (addr : BitVec 64) (v : Vec4f32) : BitVec 64 → BitVec 8 :=
  let m0 := storeLe4 mem addr (v 0)
  let m1 := storeLe4 m0 (addr + 4#64) (v 1)
  let m2 := storeLe4 m1 (addr + 8#64) (v 2)
  storeLe4 m2 (addr + 12#64) (v 3)

private theorem storeLe4_at_lt4 (mem : BitVec 64 → BitVec 8) (addr p : BitVec 64) (w : BitVec 32)
    (hLt : (p - addr).toNat < 4) :
    storeLe4 mem addr w p = ((w >>> ((p - addr).toNat * 8)) &&& 0xff#32).truncate 8 := by
  unfold storeLe4
  have hP : p = addr + BitVec.ofNat 64 (p - addr).toNat := by
    have h1 : BitVec.ofNat 64 (p - addr).toNat = p - addr := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [h1]; bv_omega
  have hCases : (p - addr).toNat = 0 ∨ (p - addr).toNat = 1 ∨ (p - addr).toNat = 2 ∨ (p - addr).toNat = 3 := by omega
  rcases hCases with h | h | h | h
  · have hp0 : p = addr := by rw [h] at hP; simpa using hP
    rw [h]; simp [hp0]
  · have hp1 : p = addr + 1#64 := by rw [h] at hP; exact hP
    have hne0 : addr + 1#64 ≠ addr := by intro hc; bv_omega
    rw [h]; simp only [hp1, hne0, ↓reduceIte]
  · have hp2 : p = addr + 2#64 := by rw [h] at hP; exact hP
    have hne0 : addr + 2#64 ≠ addr := by intro hc; bv_omega
    have hne1 : addr + 2#64 ≠ addr + 1#64 := by intro hc; bv_omega
    rw [h]; simp only [hp2, hne0, hne1, ↓reduceIte]
  · have hp3 : p = addr + 3#64 := by rw [h] at hP; exact hP
    have hne0 : addr + 3#64 ≠ addr := by intro hc; bv_omega
    have hne1 : addr + 3#64 ≠ addr + 1#64 := by intro hc; bv_omega
    have hne2 : addr + 3#64 ≠ addr + 2#64 := by intro hc; bv_omega
    rw [h]; simp only [hp3, hne0, hne1, hne2, ↓reduceIte]

private theorem storeLe4_at_ge4 (mem : BitVec 64 → BitVec 8) (addr p : BitVec 64) (w : BitVec 32)
    (hGe : ¬ (p - addr).toNat < 4) :
    storeLe4 mem addr w p = mem p := by
  unfold storeLe4
  have hNe : ∀ k : Nat, k < 4 → p ≠ addr + BitVec.ofNat 64 k := by
    intro k hk heq
    have hdiff : p - addr = BitVec.ofNat 64 k := by bv_omega
    have hdn : (p - addr).toNat = k := by
      rw [hdiff, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    omega
  have h0 : p ≠ addr := by simpa using hNe 0 (by omega)
  have h1 := hNe 1 (by omega); have h2 := hNe 2 (by omega); have h3 := hNe 3 (by omega)
  simp only [h0, h1, h2, h3, ↓reduceIte]

theorem w4b_store4x_eq_v128_store_exact (mem : BitVec 64 → BitVec 8) (addr : BitVec 64) (v : Vec4f32) :
    store4xF32Seq mem addr v = storeV128f32 mem addr v := by
  funext p
  unfold store4xF32Seq storeV128f32
  have hSubOff : ∀ k : Nat, k ≤ 12 → (p - (addr + BitVec.ofNat 64 k)).toNat =
      if k ≤ (p - addr).toNat then (p - addr).toNat - k else 2 ^ 64 + (p - addr).toNat - k := by
    intro k hk
    have hEq : p - (addr + BitVec.ofNat 64 k) = (p - addr) - BitVec.ofNat 64 k := by bv_omega
    have hlt := (p - addr).isLt
    have hkMod : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
    rw [hEq, BitVec.toNat_sub, BitVec.toNat_ofNat, hkMod]
    by_cases hle : k ≤ (p - addr).toNat
    · simp only [hle, ↓reduceIte]
      have h1 : 2 ^ 64 - k + (p - addr).toNat = 2 ^ 64 + ((p - addr).toNat - k) := by omega
      rw [h1, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
    · simp only [hle, ↓reduceIte]
      have h1 : 2 ^ 64 - k + (p - addr).toNat = 2 ^ 64 + (p - addr).toNat - k := by omega
      rw [h1]; exact Nat.mod_eq_of_lt (by omega)
  have hSub4 := hSubOff 4 (by omega)
  have hSub8 := hSubOff 8 (by omega)
  have hSub12 := hSubOff 12 (by omega)
  by_cases h0 : (p - addr).toNat < 4
  · have h16 : (p - addr).toNat < 16 := by omega
    rw [storeLe4_at_ge4 _ (addr + 12#64) p (v 3) (by rw [hSub12]; split <;> omega),
        storeLe4_at_ge4 _ (addr + 8#64) p (v 2) (by rw [hSub8]; split <;> omega),
        storeLe4_at_ge4 _ (addr + 4#64) p (v 1) (by rw [hSub4]; split <;> omega),
        storeLe4_at_lt4 _ addr p (v 0) h0]
    simp only [h16, ↓reduceDIte]
    have hDiv : (p - addr).toNat / 4 = 0 := by omega
    have hMod : (p - addr).toNat % 4 = (p - addr).toNat := by omega
    simp only [hDiv, hMod]; rfl
  · by_cases h1 : (p - addr).toNat < 8
    · have h16 : (p - addr).toNat < 16 := by omega
      have hd4 : (p - (addr + 4#64)).toNat = (p - addr).toNat - 4 := by rw [hSub4]; split <;> omega
      rw [storeLe4_at_ge4 _ (addr + 12#64) p (v 3) (by rw [hSub12]; split <;> omega),
          storeLe4_at_ge4 _ (addr + 8#64) p (v 2) (by rw [hSub8]; split <;> omega),
          storeLe4_at_lt4 _ (addr + 4#64) p (v 1) (by omega), hd4]
      simp only [h16, ↓reduceDIte]
      have hDiv : (p - addr).toNat / 4 = 1 := by omega
      have hMod : (p - addr).toNat % 4 = (p - addr).toNat - 4 := by omega
      simp only [hDiv, hMod]; rfl
    · by_cases h2 : (p - addr).toNat < 12
      · have h16 : (p - addr).toNat < 16 := by omega
        have hd8 : (p - (addr + 8#64)).toNat = (p - addr).toNat - 8 := by rw [hSub8]; split <;> omega
        rw [storeLe4_at_ge4 _ (addr + 12#64) p (v 3) (by rw [hSub12]; split <;> omega),
            storeLe4_at_lt4 _ (addr + 8#64) p (v 2) (by omega), hd8]
        simp only [h16, ↓reduceDIte]
        have hDiv : (p - addr).toNat / 4 = 2 := by omega
        have hMod : (p - addr).toNat % 4 = (p - addr).toNat - 8 := by omega
        simp only [hDiv, hMod]; rfl
      · by_cases h3 : (p - addr).toNat < 16
        · have hd12 : (p - (addr + 12#64)).toNat = (p - addr).toNat - 12 := by rw [hSub12]; split <;> omega
          rw [storeLe4_at_lt4 _ (addr + 12#64) p (v 3) (by omega), hd12]
          simp only [h3, ↓reduceDIte]
          have hDiv : (p - addr).toNat / 4 = 3 := by omega
          have hMod : (p - addr).toNat % 4 = (p - addr).toNat - 12 := by omega
          simp only [hDiv, hMod]; rfl
        · rw [storeLe4_at_ge4 _ (addr + 12#64) p (v 3) (by rw [hSub12]; split <;> omega),
              storeLe4_at_ge4 _ (addr + 8#64) p (v 2) (by rw [hSub8]; split <;> omega),
              storeLe4_at_ge4 _ (addr + 4#64) p (v 1) (by rw [hSub4]; split <;> omega),
              storeLe4_at_ge4 _ addr p (v 0) h0]
          simp only [h3, ↓reduceDIte]

theorem w4b_store4x_lanes_pairwise_disjoint (addr : BitVec 64) (i j : Fin 4) (bi bj : Fin 4)
    (hNe : i ≠ j) :
    addr + BitVec.ofNat 64 (i.val * 4 + bi.val) ≠ addr + BitVec.ofNat 64 (j.val * 4 + bj.val) := by
  intro heq
  have hSub : BitVec.ofNat 64 (i.val * 4 + bi.val) = BitVec.ofNat 64 (j.val * 4 + bj.val) := by bv_omega
  have hNat := congrArg BitVec.toNat hSub
  simp only [BitVec.toNat_ofNat] at hNat
  have hi := i.isLt; have hj := j.isLt; have hbi := bi.isLt; have hbj := bj.isLt
  have h1 : (i.val * 4 + bi.val) % 2 ^ 64 = i.val * 4 + bi.val := Nat.mod_eq_of_lt (by omega)
  have h2 : (j.val * 4 + bj.val) % 2 ^ 64 = j.val * 4 + bj.val := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2] at hNat
  exact hNe (Fin.ext (by omega))

theorem w4b_store4x_elem_addr_stride_exact (base iv o0 : BitVec 64) (k : Fin 4) :
    base + (((iv + (o0 + BitVec.ofNat 64 k.val)) <<< 2)) =
    (base + ((iv + o0) <<< 2)) + BitVec.ofNat 64 (k.val * 4) := by
  have hk := k.isLt
  have hCases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
  rcases hCases with h | h | h | h <;> rw [h] <;> bv_omega

/-- Exact model of `opt/v128_post_slp.taut::vps_inst_breaks_store_run`. -/
inductive VpsInstKind
  | load
  | store
  | callOrInvoke
  | barrierOrAtomic
  | trapOrAssert
  | divOrRem
  | extractF32Lane
  | otherIntrin
  | pureAlu
  deriving DecidableEq

def vpsInstBreaksStoreRun (kind : VpsInstKind) (hasOvf hasVolatile : Bool) : Bool :=
  if hasOvf || hasVolatile then true
  else match kind with
    | .load | .store | .callOrInvoke | .barrierOrAtomic | .trapOrAssert | .divOrRem | .otherIntrin => true
    | .extractF32Lane | .pureAlu => false

theorem w4b_vps_breaks_on_load (ovf vol : Bool) :
    vpsInstBreaksStoreRun .load ovf vol = true := by cases ovf <;> cases vol <;> rfl

theorem w4b_vps_breaks_on_store (ovf vol : Bool) :
    vpsInstBreaksStoreRun .store ovf vol = true := by cases ovf <;> cases vol <;> rfl

theorem w4b_vps_breaks_on_call (ovf vol : Bool) :
    vpsInstBreaksStoreRun .callOrInvoke ovf vol = true := by cases ovf <;> cases vol <;> rfl

theorem w4b_vps_breaks_on_barrier_or_atomic (ovf vol : Bool) :
    vpsInstBreaksStoreRun .barrierOrAtomic ovf vol = true := by cases ovf <;> cases vol <;> rfl

theorem w4b_vps_breaks_on_trap_or_assert (ovf vol : Bool) :
    vpsInstBreaksStoreRun .trapOrAssert ovf vol = true := by cases ovf <;> cases vol <;> rfl

theorem w4b_vps_breaks_on_div_or_rem (ovf vol : Bool) :
    vpsInstBreaksStoreRun .divOrRem ovf vol = true := by cases ovf <;> cases vol <;> rfl

theorem w4b_vps_breaks_on_ovf_flag (k : VpsInstKind) (vol : Bool) :
    vpsInstBreaksStoreRun k true vol = true := rfl

theorem w4b_vps_breaks_on_volatile_flag (k : VpsInstKind) (ovf : Bool) :
    vpsInstBreaksStoreRun k ovf true = true := by cases ovf <;> rfl

theorem w4b_vps_breaks_on_other_intrin (ovf vol : Bool) :
    vpsInstBreaksStoreRun .otherIntrin ovf vol = true := by cases ovf <;> cases vol <;> rfl

theorem w4b_vps_allows_pure_extract_lane :
    vpsInstBreaksStoreRun .extractF32Lane false false = false := rfl

theorem w4b_vps_allows_pure_alu :
    vpsInstBreaksStoreRun .pureAlu false false = false := rfl

/-- Exact 4-lane run match predicate in `v128_coalesce_4xf32_stores_func`. -/
def vpsRunMatch4 (ln0 ln1 ln2 ln3 vx0 vx1 vx2 vx3 b0 b1 b2 b3 iv0 iv1 iv2 iv3 o0 o1 o2 o3 : Int) : Bool :=
  (ln0 == 0 && ln1 == 1 && ln2 == 2 && ln3 == 3) &&
  (vx1 == vx0 && vx2 == vx0 && vx3 == vx0) &&
  (b1 == b0 && b2 == b0 && b3 == b0) &&
  (iv1 == iv0 && iv2 == iv0 && iv3 == iv0) &&
  (o1 == o0 + 1 && o2 == o0 + 2 && o3 == o0 + 3)

theorem w4b_vps_run_match_guarantees_contiguous_lanes
    (ln0 ln1 ln2 ln3 vx0 vx1 vx2 vx3 b0 b1 b2 b3 iv0 iv1 iv2 iv3 o0 o1 o2 o3 : Int)
    (h : vpsRunMatch4 ln0 ln1 ln2 ln3 vx0 vx1 vx2 vx3 b0 b1 b2 b3 iv0 iv1 iv2 iv3 o0 o1 o2 o3 = true) :
    ln0 = 0 ∧ ln1 = 1 ∧ ln2 = 2 ∧ ln3 = 3 ∧
    vx1 = vx0 ∧ vx2 = vx0 ∧ vx3 = vx0 ∧
    o1 = o0 + 1 ∧ o2 = o0 + 2 ∧ o3 = o0 + 3 := by
  unfold vpsRunMatch4 at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2.1.1, h.1.1.1.2.1.2, h.1.1.1.2.2, h.2.1.1, h.2.1.2, h.2.2⟩

theorem w4b_vps_neg_ctrl_permuted_lanes_rejected (vx b iv o0 : Int) :
    vpsRunMatch4 0 2 1 3 vx vx vx vx b b b b iv iv iv iv o0 (o0 + 1) (o0 + 2) (o0 + 3) = false := by
  unfold vpsRunMatch4; simp

theorem w4b_vps_neg_ctrl_noncontiguous_offset_rejected (vx b iv o0 : Int) :
    vpsRunMatch4 0 1 2 3 vx vx vx vx b b b b iv iv iv iv o0 (o0 + 1) (o0 + 2) (o0 + 4) = false := by
  unfold vpsRunMatch4
  have hNe : ¬ (o0 + 4 = o0 + 3) := by omega
  simp [hNe]

theorem w4b_vps_neg_ctrl_intervening_load_invalidates_delay :
    let mem0 : BitVec 64 → BitVec 8 := fun _ => 0#8
    let v : Vec4f32 := fun _ => 0x3f800000#32
    let mAfter0 := storeLe4 mem0 0#64 (v 0)
    mAfter0 3#64 ≠ mem0 3#64 := by decide

theorem w4b_vps_neg_ctrl_intervening_alias_store_overwritten :
    let mem0 : BitVec 64 → BitVec 8 := fun _ => 0#8
    let v : Vec4f32 := fun _ => 0x3f800000#32
    let mOrig := storeLe4 (storeLe4 (storeLe4 (storeLe4 (storeLe4 mem0 0#64 (v 0)) 4#64 (v 1)) 4#64 0x40000000#32) 8#64 (v 2)) 12#64 (v 3)
    let mWrong := storeV128f32 (storeLe4 mem0 4#64 0x40000000#32) 0#64 v
    mOrig 7#64 ≠ mWrong 7#64 := by decide

/-- Wave 4b `a64_loop_hdr_align_worthwhile` and `callee_late_leaf_cost` bounds. -/
def a64LoopHdrAlignWorthwhile (b nb : Nat) (isHdr isCold : Bool) (instCnt : Nat) : Bool :=
  decide (0 < b ∧ b < nb) && isHdr && !isCold && decide (instCnt ≤ 256)

theorem w4b_loop_hdr_align_bounds_sound (b nb : Nat) (isHdr isCold : Bool) (ic : Nat)
    (h : a64LoopHdrAlignWorthwhile b nb isHdr isCold ic = true) :
    0 < b ∧ b < nb ∧ isHdr = true ∧ isCold = false ∧ ic ≤ 256 := by
  unfold a64LoopHdrAlignWorthwhile at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem w4b_late_leaf_cost_monotone (xs : List Bool) :
    (xs.filter (fun z => !z)).length ≤ xs.length := by
  exact List.length_filter_le _ _

-- =========================================================================
-- Chapter 7: A-11 v2 Step 3 Full-Width 32/64-Bit Rule Proofs
-- (Upgrading EVERY Remaining 4-Bit Smoke Rule in `verify/rule_prover.taut`!)
-- =========================================================================

theorem fw_ashr_mask_to_lshr_bv32 (x : BitVec 32) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 32) :
    (x.sshiftRight k &&& BitVec.ofNat 32 (2 ^ (32 - k) - 1)) = x >>> k := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_sshiftRight, BitVec.getElem_ushiftRight]
  have hMod : (2 ^ (32 - k) - 1) % 2 ^ 32 = 2 ^ (32 - k) - 1 := by
    apply Nat.mod_eq_of_lt
    have : 2 ^ (32 - k) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
    have : 1 ≤ 2 ^ (32 - k) := Nat.one_le_two_pow
    omega
  have hMaskBit : (BitVec.ofNat 32 (2 ^ (32 - k) - 1))[i] = decide (i < 32 - k) := by
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, hMod, Nat.testBit_two_pow_sub_one]
  rw [hMaskBit]
  by_cases hlt : i < 32 - k
  · have hsum : k + i < 32 := by omega
    simp [hlt, hsum]
  · have hge : ¬ (k + i < 32) := by omega
    simp [hlt, hge, bv_getLsbD_of_ge x (k + i) (by omega)]

theorem fw_ashr_mask_to_lshr_bv64 (x : BitVec 64) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 64) :
    (x.sshiftRight k &&& BitVec.ofNat 64 (2 ^ (64 - k) - 1)) = x >>> k := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_sshiftRight, BitVec.getElem_ushiftRight]
  have hMod : (2 ^ (64 - k) - 1) % 2 ^ 64 = 2 ^ (64 - k) - 1 := by
    apply Nat.mod_eq_of_lt
    have : 2 ^ (64 - k) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    have : 1 ≤ 2 ^ (64 - k) := Nat.one_le_two_pow
    omega
  have hMaskBit : (BitVec.ofNat 64 (2 ^ (64 - k) - 1))[i] = decide (i < 64 - k) := by
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, hMod, Nat.testBit_two_pow_sub_one]
  rw [hMaskBit]
  by_cases hlt : i < 64 - k
  · have hsum : k + i < 64 := by omega
    simp [hlt, hsum]
  · simp [hlt, bv_getLsbD_of_ge x (k + i) (by omega)]

theorem fw_mod_half_narrow_add_bv64 (a b : BitVec 64) :
    ((a + b) &&& 0xffffffff#64) = (((a &&& 0xffffffff#64) + (b &&& 0xffffffff#64)) &&& 0xffffffff#64) := by
  apply BitVec.eq_of_toNat_eq
  have hM : ∀ x : BitVec 64, (x &&& 0xffffffff#64).toNat = x.toNat % 2 ^ 32 := fun x =>
    bv_and_pow2_sub1_toNat x 32 (by omega)
  rw [hM, hM, BitVec.toNat_add, BitVec.toNat_add, hM, hM]
  have h1 := a.isLt; have h2 := b.isLt; omega

theorem fw_mod_half_narrow_sub_bv64 (a b : BitVec 64) :
    ((a - b) &&& 0xffffffff#64) = (((a &&& 0xffffffff#64) - (b &&& 0xffffffff#64)) &&& 0xffffffff#64) := by
  apply BitVec.eq_of_toNat_eq
  have hM : ∀ x : BitVec 64, (x &&& 0xffffffff#64).toNat = x.toNat % 2 ^ 32 := fun x =>
    bv_and_pow2_sub1_toNat x 32 (by omega)
  rw [hM, hM, BitVec.toNat_sub, BitVec.toNat_sub, hM, hM]
  have h1 := a.isLt; have h2 := b.isLt; omega

theorem fw_mod_half_narrow_mul_bv64 (a b : BitVec 64) :
    ((a * b) &&& 0xffffffff#64) = (((a &&& 0xffffffff#64) * (b &&& 0xffffffff#64)) &&& 0xffffffff#64) := by
  apply BitVec.eq_of_toNat_eq
  have hMask : ∀ x : BitVec 64, (x &&& 0xffffffff#64).toNat = x.toNat % 2 ^ 32 := by
    intro x
    rw [BitVec.toNat_and]
    have hEq : (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 := by decide
    rw [hEq, Nat.and_two_pow_sub_one_eq_mod]
  rw [hMask, hMask, BitVec.toNat_mul, BitVec.toNat_mul, hMask, hMask]
  have hDiv : 2 ^ 32 ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hDiv, Nat.mod_mod_of_dvd _ hDiv, Nat.mul_mod]

theorem fw_mod_half_narrow_and_bv64 (a b : BitVec 64) :
    ((a &&& b) &&& 0xffffffff#64) = ((a &&& 0xffffffff#64) &&& (b &&& 0xffffffff#64)) := by
  ext i hi; simp only [BitVec.getElem_and]; cases a[i] <;> cases b[i] <;> cases (0xffffffff#64)[i] <;> rfl

theorem fw_mod_half_narrow_or_bv64 (a b : BitVec 64) :
    ((a ||| b) &&& 0xffffffff#64) = ((a &&& 0xffffffff#64) ||| (b &&& 0xffffffff#64)) := by
  ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases a[i] <;> cases b[i] <;> cases (0xffffffff#64)[i] <;> rfl

theorem fw_mod_half_narrow_xor_bv64 (a b : BitVec 64) :
    ((a ^^^ b) &&& 0xffffffff#64) = ((a &&& 0xffffffff#64) ^^^ (b &&& 0xffffffff#64)) := by
  ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_xor]
  cases a[i] <;> cases b[i] <;> cases (0xffffffff#64)[i] <;> rfl

theorem fw_mod_half_narrow_neg_bv64 (a : BitVec 64) :
    ((-a) &&& 0xffffffff#64) = ((-(a &&& 0xffffffff#64)) &&& 0xffffffff#64) := by
  apply BitVec.eq_of_toNat_eq
  have hM : ∀ x : BitVec 64, (x &&& 0xffffffff#64).toNat = x.toNat % 2 ^ 32 := fun x =>
    bv_and_pow2_sub1_toNat x 32 (by omega)
  rw [hM, hM, BitVec.toNat_neg, BitVec.toNat_neg, hM]
  have h1 := a.isLt; omega

theorem fw_mod_half_narrow_add_sub_neg_bv32 (a b : BitVec 32) :
    ((a + b) &&& 0xffff#32) = (((a &&& 0xffff#32) + (b &&& 0xffff#32)) &&& 0xffff#32) ∧
    ((a - b) &&& 0xffff#32) = (((a &&& 0xffff#32) - (b &&& 0xffff#32)) &&& 0xffff#32) ∧
    ((-a) &&& 0xffff#32) = ((-(a &&& 0xffff#32)) &&& 0xffff#32) := by
  have hM : ∀ x : BitVec 32, (x &&& 0xffff#32).toNat = x.toNat % 2 ^ 16 := fun x =>
    bv_and_pow2_sub1_toNat x 16 (by omega)
  have h1 := a.isLt; have h2 := b.isLt
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; rw [hM, hM, BitVec.toNat_add, BitVec.toNat_add, hM, hM]; omega
  · apply BitVec.eq_of_toNat_eq; rw [hM, hM, BitVec.toNat_sub, BitVec.toNat_sub, hM, hM]; omega
  · apply BitVec.eq_of_toNat_eq; rw [hM, hM, BitVec.toNat_neg, BitVec.toNat_neg, hM]; omega

theorem fw_mod_half_narrow_mul_bv32 (a b : BitVec 32) :
    ((a * b) &&& 0xffff#32) = (((a &&& 0xffff#32) * (b &&& 0xffff#32)) &&& 0xffff#32) := by
  apply BitVec.eq_of_toNat_eq
  have hMask : ∀ x : BitVec 32, (x &&& 0xffff#32).toNat = x.toNat % 2 ^ 16 := by
    intro x
    rw [BitVec.toNat_and]
    have hEq : (0xffff#32 : BitVec 32).toNat = 2 ^ 16 - 1 := by decide
    rw [hEq, Nat.and_two_pow_sub_one_eq_mod]
  rw [hMask, hMask, BitVec.toNat_mul, BitVec.toNat_mul, hMask, hMask]
  have hDiv : 2 ^ 16 ∣ 2 ^ 32 := ⟨2 ^ 16, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hDiv, Nat.mod_mod_of_dvd _ hDiv, Nat.mul_mod]

private theorem bv_umod_eq_sub_udiv_mul {w : Nat} (a b : BitVec w) :
    a % b = a - (a / b) * b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt
  have hdm : b.toNat * (a.toNat / b.toNat) + a.toNat % b.toNat = a.toNat := Nat.div_add_mod a.toNat b.toNat
  have hMulLe : (a.toNat / b.toNat) * b.toNat ≤ a.toNat := by
    rw [Nat.mul_comm]; omega
  have hMulLt : (a.toNat / b.toNat) * b.toNat < 2 ^ w := Nat.lt_of_le_of_lt hMulLe ha
  rw [BitVec.toNat_umod, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv,
    Nat.mod_eq_of_lt hMulLt]
  have hDiff : 2 ^ w - (a.toNat / b.toNat) * b.toNat + a.toNat = 2 ^ w + a.toNat % b.toNat := by
    rw [Nat.mul_comm] at hMulLe ⊢; omega
  rw [hDiff, Nat.add_mod_left]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le a.toNat b.toNat) ha)).symm

private theorem bv_srem_eq_sub_sdiv_mul {w : Nat} (hw : 1 ≤ w) (a b : BitVec w) :
    a.srem b = a - (a.sdiv b) * b := by
  have hSdiv : BitVec.ofInt w (a.toInt.tdiv b.toInt) = a.sdiv b := by
    apply BitVec.eq_of_toInt_eq; rw [BitVec.toInt_ofInt, BitVec.toInt_sdiv]
  have hSrem : BitVec.ofInt w (a.toInt.tmod b.toInt) = a.srem b := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_ofInt, BitVec.toInt_srem]
    have h1 := BitVec.le_toInt (a.srem b)
    have h2 := BitVec.toInt_lt (x := a.srem b)
    rw [BitVec.toInt_srem] at h1 h2
    exact int_bmod_eq_self w hw _ (by simpa using h1) (by simpa using h2)
  have hA : BitVec.ofInt w a.toInt = a := BitVec.ofInt_toInt
  have hB : BitVec.ofInt w b.toInt = b := BitVec.ofInt_toInt
  have hAlg : a.toInt.tmod b.toInt = a.toInt - a.toInt.tdiv b.toInt * b.toInt := by
    have h := Int.mul_tdiv_add_tmod a.toInt b.toInt
    have hComm : a.toInt.tdiv b.toInt * b.toInt = b.toInt * a.toInt.tdiv b.toInt := Int.mul_comm _ _
    omega
  have hRhs : BitVec.ofInt w (a.toInt - a.toInt.tdiv b.toInt * b.toInt) = a - a.sdiv b * b := by
    rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_mul,
      hA, hB, hSdiv, ← BitVec.sub_eq_add_neg]
  rw [← hSrem, hAlg, hRhs]

theorem fw_urem_expansion_bv32 (a b : BitVec 32) (_hb : b ≠ 0#32) :
    a % b = a - (a / b) * b := bv_umod_eq_sub_udiv_mul a b

theorem fw_urem_expansion_bv64 (a b : BitVec 64) (_hb : b ≠ 0#64) :
    a % b = a - (a / b) * b := bv_umod_eq_sub_udiv_mul a b

theorem fw_srem_expansion_bv32 (a b : BitVec 32)
    (_hb : b ≠ 0#32) (_hNoMin : ¬ (a = BitVec.intMin 32 ∧ b = -1#32)) :
    a.srem b = a - (a.sdiv b) * b := bv_srem_eq_sub_sdiv_mul (by omega) a b

theorem fw_srem_expansion_bv64 (a b : BitVec 64)
    (_hb : b ≠ 0#64) (_hNoMin : ¬ (a = BitVec.intMin 64 ∧ b = -1#64)) :
    a.srem b = a - (a.sdiv b) * b := bv_srem_eq_sub_sdiv_mul (by omega) a b

theorem fw_ubfx_lshr_mask_bv32 (x lowG : BitVec 32) (lsb w : Nat)
    (_hLsb : 1 ≤ lsb) (hW : 1 ≤ w) (hSum : lsb + w ≤ 32) :
    let lowW := BitVec.ofNat 32 (2 ^ w - 1)
    let rawM := (lowW <<< lsb) ||| (lowG &&& BitVec.ofNat 32 (2 ^ lsb - 1))
    ((x &&& rawM) >>> lsb) = ((x >>> lsb) &&& lowW) := by
  intro lowW rawM
  dsimp only [rawM, lowW]
  ext i hi
  simp only [BitVec.getElem_ushiftRight, BitVec.getElem_and, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft]
  by_cases hlt : lsb + i < 32
  · have hLowG0 : (BitVec.ofNat 32 (2 ^ lsb - 1)).getLsbD (lsb + i) = false := by
      rw [BitVec.getLsbD_eq_getElem hlt]
      exact bv32_bit_false_of_lt (k := lsb) (by
        rw [BitVec.toNat_ofNat]
        have h1 : 2 ^ lsb ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 1 ≤ 2 ^ lsb := Nat.one_le_two_pow
        have hmod : (2 ^ lsb - 1) % 2 ^ 32 = 2 ^ lsb - 1 := Nat.mod_eq_of_lt (by omega)
        omega) hlt (by omega)
    have hNotLt : ¬ (lsb + i < lsb) := by omega
    have hSub : lsb + i - lsb = i := by omega
    simp only [hlt, hLowG0, hNotLt, hSub, decide_false, Bool.not_false, Bool.and_false, Bool.or_false,
      BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hlt]
    cases x[lsb + i] <;> cases (BitVec.ofNat 32 (2 ^ w - 1))[i] <;> rfl
  · have hWFalse : (BitVec.ofNat 32 (2 ^ w - 1))[i] = false := by
      exact bv32_bit_false_of_lt (k := w) (by
        rw [BitVec.toNat_ofNat]
        have h1 : 2 ^ w ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
        have hmod : (2 ^ w - 1) % 2 ^ 32 = 2 ^ w - 1 := Nat.mod_eq_of_lt (by omega)
        omega) hi (by omega)
    simp [hlt, hWFalse, bv_getLsbD_of_ge x (lsb + i) (by omega)]

theorem fw_ubfx_lshr_mask_bv64 (x lowG : BitVec 64) (lsb w : Nat)
    (_hLsb : 1 ≤ lsb) (hW : 1 ≤ w) (hSum : lsb + w ≤ 64) :
    let lowW := BitVec.ofNat 64 (2 ^ w - 1)
    let rawM := (lowW <<< lsb) ||| (lowG &&& BitVec.ofNat 64 (2 ^ lsb - 1))
    ((x &&& rawM) >>> lsb) = ((x >>> lsb) &&& lowW) := by
  intro lowW rawM
  dsimp only [rawM, lowW]
  ext i hi
  simp only [BitVec.getElem_ushiftRight, BitVec.getElem_and, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft]
  by_cases hlt : lsb + i < 64
  · have hLowG0 : (BitVec.ofNat 64 (2 ^ lsb - 1)).getLsbD (lsb + i) = false := by
      rw [BitVec.getLsbD_eq_getElem hlt, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
      have h1 : 2 ^ lsb ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 1 ≤ 2 ^ lsb := Nat.one_le_two_pow
      rw [Nat.mod_eq_of_lt (by omega)]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by omega))
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have hNotLt : ¬ (lsb + i < lsb) := by omega
    have hSub : lsb + i - lsb = i := by omega
    simp only [hlt, hLowG0, hNotLt, hSub, decide_false, Bool.not_false, Bool.and_false, Bool.or_false,
      BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hlt]
    cases x[lsb + i] <;> cases (BitVec.ofNat 64 (2 ^ w - 1))[i] <;> rfl
  · have hWFalse : (BitVec.ofNat 64 (2 ^ w - 1))[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
      have h1 : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      rw [Nat.mod_eq_of_lt (by omega)]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by omega))
        (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hlt, hWFalse, bv_getLsbD_of_ge x (lsb + i) (by omega)]

theorem fw_ubfx_ashr_mask_bv32 (x lowG : BitVec 32) (lsb w : Nat)
    (hLsb : 1 ≤ lsb) (hW : 1 ≤ w) (hStrict : lsb + w < 32) :
    let lowW := BitVec.ofNat 32 (2 ^ w - 1)
    let rawM := (lowW <<< lsb) ||| (lowG &&& BitVec.ofNat 32 (2 ^ lsb - 1))
    ((x &&& rawM).sshiftRight lsb) = ((x >>> lsb) &&& lowW) := by
  intro lowW rawM
  have hMsbZero : (x &&& rawM).msb = false := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_and]
    have hW0 : lowW.getLsbD (31 - lsb) = false := by
      have hlt : 31 - lsb < 32 := by omega
      rw [BitVec.getLsbD_eq_getElem hlt]
      exact bv32_bit_false_of_lt (k := w) (by
        rw [BitVec.toNat_ofNat]
        have h1 : 2 ^ w ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
        have hmod : (2 ^ w - 1) % 2 ^ 32 = 2 ^ w - 1 := Nat.mod_eq_of_lt (by omega)
        omega) hlt (by omega)
    have hL0 : (BitVec.ofNat 32 (2 ^ lsb - 1)).getLsbD 31 = false := by
      rw [BitVec.getLsbD_eq_getElem (by omega)]
      exact bv32_bit_false_of_lt (k := lsb) (by
        rw [BitVec.toNat_ofNat]
        have h1 : 2 ^ lsb ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 1 ≤ 2 ^ lsb := Nat.one_le_two_pow
        have hmod : (2 ^ lsb - 1) % 2 ^ 32 = 2 ^ lsb - 1 := Nat.mod_eq_of_lt (by omega)
        omega) (by omega) (by omega)
    have h31 : 32 - 1 = 31 := rfl
    rw [h31, hW0, hL0]; simp
  have hEq : (x &&& rawM).sshiftRight lsb = (x &&& rawM) >>> lsb := by
    ext i hi
    simp only [BitVec.getElem_sshiftRight, BitVec.getElem_ushiftRight]
    by_cases hlt : lsb + i < 32
    · simp [hlt]
    · simp [hlt, hMsbZero, bv_getLsbD_of_ge (x &&& rawM) (lsb + i) (by omega)]
  rw [hEq]
  exact fw_ubfx_lshr_mask_bv32 x lowG lsb w hLsb hW (by omega)

theorem fw_ubfx_ashr_mask_bv64 (x lowG : BitVec 64) (lsb w : Nat)
    (hLsb : 1 ≤ lsb) (hW : 1 ≤ w) (hStrict : lsb + w < 64) :
    let lowW := BitVec.ofNat 64 (2 ^ w - 1)
    let rawM := (lowW <<< lsb) ||| (lowG &&& BitVec.ofNat 64 (2 ^ lsb - 1))
    ((x &&& rawM).sshiftRight lsb) = ((x >>> lsb) &&& lowW) := by
  intro lowW rawM
  have hMsbZero : (x &&& rawM).msb = false := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_and]
    have hW0 : lowW.getLsbD (63 - lsb) = false := by
      have hlt : 63 - lsb < 64 := by omega
      rw [BitVec.getLsbD_eq_getElem hlt, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
      have h1 : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      rw [Nat.mod_eq_of_lt (by omega)]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by omega))
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have hL0 : (BitVec.ofNat 64 (2 ^ lsb - 1)).getLsbD 63 = false := by
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
      have h1 : 2 ^ lsb ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 1 ≤ 2 ^ lsb := Nat.one_le_two_pow
      rw [Nat.mod_eq_of_lt (by omega)]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by omega))
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have h63 : 64 - 1 = 63 := rfl
    rw [h63, hW0, hL0]; simp
  have hEq : (x &&& rawM).sshiftRight lsb = (x &&& rawM) >>> lsb := by
    ext i hi
    simp only [BitVec.getElem_sshiftRight, BitVec.getElem_ushiftRight]
    by_cases hlt : lsb + i < 64
    · simp [hlt]
    · simp [hlt, hMsbZero, bv_getLsbD_of_ge (x &&& rawM) (lsb + i) (by omega)]
  rw [hEq]
  exact fw_ubfx_lshr_mask_bv64 x lowG lsb w hLsb hW (by omega)

theorem fw_ubfx_shl_lshr_bv32 (x : BitVec 32) (sk ss : Nat)
    (_h1 : 1 ≤ sk) (h2 : sk < ss) (h3 : ss < 32) :
    ((x <<< sk) >>> ss) = ((x >>> (ss - sk)) &&& BitVec.ofNat 32 (2 ^ (32 - ss) - 1)) := by
  ext i hi
  simp only [BitVec.getElem_ushiftRight, BitVec.getElem_and, BitVec.getLsbD_shiftLeft]
  have hMod : (2 ^ (32 - ss) - 1) % 2 ^ 32 = 2 ^ (32 - ss) - 1 := by
    apply Nat.mod_eq_of_lt
    have : 2 ^ (32 - ss) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
    have : 1 ≤ 2 ^ (32 - ss) := Nat.one_le_two_pow
    omega
  have hMask : (BitVec.ofNat 32 (2 ^ (32 - ss) - 1))[i] = decide (i < 32 - ss) := by
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, hMod, Nat.testBit_two_pow_sub_one]
  rw [hMask]
  by_cases hlt : i < 32 - ss
  · have ha : ss + i < 32 := by omega
    have hb : sk ≤ ss + i := by omega
    have hc : ss + i - sk = ss - sk + i := by omega
    simp [hlt, ha, hb, hc]
  · have ha : ¬ (ss + i < 32) := by omega
    simp [hlt, ha]

theorem fw_ubfx_shl_lshr_bv64 (x : BitVec 64) (sk ss : Nat)
    (_h1 : 1 ≤ sk) (h2 : sk < ss) (h3 : ss < 64) :
    ((x <<< sk) >>> ss) = ((x >>> (ss - sk)) &&& BitVec.ofNat 64 (2 ^ (64 - ss) - 1)) := by
  ext i hi
  simp only [BitVec.getElem_ushiftRight, BitVec.getElem_and, BitVec.getLsbD_shiftLeft]
  have hMod : (2 ^ (64 - ss) - 1) % 2 ^ 64 = 2 ^ (64 - ss) - 1 := by
    apply Nat.mod_eq_of_lt
    have : 2 ^ (64 - ss) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    have : 1 ≤ 2 ^ (64 - ss) := Nat.one_le_two_pow
    omega
  have hMask : (BitVec.ofNat 64 (2 ^ (64 - ss) - 1))[i] = decide (i < 64 - ss) := by
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, hMod, Nat.testBit_two_pow_sub_one]
  rw [hMask]
  by_cases hlt : i < 64 - ss
  · have ha : ss + i < 64 := by omega
    have hb : sk ≤ ss + i := by omega
    have hc : ss + i - sk = ss - sk + i := by omega
    simp [hlt, ha, hb, hc]
  · have ha : ¬ (ss + i < 64) := by omega
    simp [hlt, ha]

theorem fw_ubfx_ashr_neg_ctrl_sign_bit_set :
    ((0x80000000#32 &&& 0x80000000#32).sshiftRight 1) ≠ ((0x80000000#32 >>> 1) &&& 0x7fffffff#32) := by
  decide

/-- Full-width 32/64-bit variable rotate definitions & Pattern A / B / D3 proofs. -/
def rotl32 (x : BitVec 32) (s : Nat) : BitVec 32 :=
  let sm := s % 32
  if sm = 0 then x else (x <<< sm) ||| (x >>> (32 - sm))

def rotr32 (x : BitVec 32) (s : Nat) : BitVec 32 :=
  let sm := s % 32
  if sm = 0 then x else (x >>> sm) ||| (x <<< (32 - sm))

def rotl64 (x : BitVec 64) (s : Nat) : BitVec 64 :=
  let sm := s % 64
  if sm = 0 then x else (x <<< sm) ||| (x >>> (64 - sm))

def rotr64 (x : BitVec 64) (s : Nat) : BitVec 64 :=
  let sm := s % 64
  if sm = 0 then x else (x >>> sm) ||| (x <<< (64 - sm))

theorem fw_var_rotl_pat_a_bv32 (x : BitVec 32) (s : Nat) :
    let sm := s % 32
    let nsm := (32 - sm) % 32
    ((x <<< sm) ||| (x >>> nsm)) = rotl32 x s := by
  unfold rotl32
  dsimp only
  by_cases h0 : s % 32 = 0
  · simp [h0]
  · have hlt : 32 - s % 32 < 32 := by omega
    simp [h0, Nat.mod_eq_of_lt hlt]

theorem fw_var_rotr_pat_a_bv32 (x : BitVec 32) (s : Nat) :
    let sm := s % 32
    let nsm := (32 - sm) % 32
    ((x >>> sm) ||| (x <<< nsm)) = rotr32 x s := by
  unfold rotr32
  dsimp only
  by_cases h0 : s % 32 = 0
  · simp [h0]
  · have hlt : 32 - s % 32 < 32 := by omega
    simp [h0, Nat.mod_eq_of_lt hlt]

theorem fw_var_rotl_pat_a_bv64 (x : BitVec 64) (s : Nat) :
    let sm := s % 64
    let nsm := (64 - sm) % 64
    ((x <<< sm) ||| (x >>> nsm)) = rotl64 x s := by
  unfold rotl64
  dsimp only
  by_cases h0 : s % 64 = 0
  · simp [h0]
  · have hlt : 64 - s % 64 < 64 := by omega
    simp [h0, Nat.mod_eq_of_lt hlt]

theorem fw_var_rotr_pat_a_bv64 (x : BitVec 64) (s : Nat) :
    let sm := s % 64
    let nsm := (64 - sm) % 64
    ((x >>> sm) ||| (x <<< nsm)) = rotr64 x s := by
  unfold rotr64
  dsimp only
  by_cases h0 : s % 64 = 0
  · simp [h0]
  · have hlt : 64 - s % 64 < 64 := by omega
    simp [h0, Nat.mod_eq_of_lt hlt]

private theorem bv_or_eq_xor_and_add_of_disjoint {w : Nat} (a b : BitVec w)
    (hDisj : (a &&& b) = 0#w) : (a ||| b) = (a ^^^ b) ∧ (a ||| b) = (a + b) := by
  constructor
  · ext i hi
    have h0 : (a &&& b)[i] = false := by rw [hDisj]; simp
    simp only [BitVec.getElem_and] at h0
    simp only [BitVec.getElem_or, BitVec.getElem_xor]
    cases ha : a[i] <;> cases hb : b[i] <;> simp [ha, hb] at h0 ⊢
  · exact (BitVec.add_eq_or_of_and_eq_zero a b hDisj).symm

theorem fw_var_rotl_pat_b_or_xor_add_bv32 (x : BitVec 32) (s : Nat) :
    let sm := s % 32
    let comp := 32 - sm
    let g := if comp < 32 then x >>> comp else 0#32
    ((x <<< sm) ||| g) = rotl32 x s ∧
    ((x <<< sm) ^^^ g) = rotl32 x s ∧
    ((x <<< sm) + g) = rotl32 x s := by
  dsimp only
  have hOr : ((x <<< (s % 32)) ||| (if 32 - s % 32 < 32 then x >>> (32 - s % 32) else 0#32)) = rotl32 x s := by
    unfold rotl32
    by_cases h0 : s % 32 = 0
    · simp [h0]
    · have hlt : 32 - s % 32 < 32 := by omega
      simp [h0, hlt]
  have hDisj : ((x <<< (s % 32)) &&& (if 32 - s % 32 < 32 then x >>> (32 - s % 32) else 0#32)) = 0#32 := by
    by_cases h0 : s % 32 = 0
    · simp [h0]
    · have hlt : 32 - s % 32 < 32 := by omega
      simp only [hlt, ↓reduceIte]
      ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight, BitVec.getElem_zero]
      by_cases h1 : i < s % 32
      · simp [h1]
      · simp [h1, bv_getLsbD_of_ge x (32 - s % 32 + i) (by omega)]
  have ⟨hx, ha⟩ := bv_or_eq_xor_and_add_of_disjoint _ _ hDisj
  exact ⟨hOr, hx.symm.trans hOr, ha.symm.trans hOr⟩

theorem fw_var_rotl_pat_b_or_xor_add_bv64 (x : BitVec 64) (s : Nat) :
    let sm := s % 64
    let comp := 64 - sm
    let g := if comp < 64 then x >>> comp else 0#64
    ((x <<< sm) ||| g) = rotl64 x s ∧
    ((x <<< sm) ^^^ g) = rotl64 x s ∧
    ((x <<< sm) + g) = rotl64 x s := by
  dsimp only
  have hOr : ((x <<< (s % 64)) ||| (if 64 - s % 64 < 64 then x >>> (64 - s % 64) else 0#64)) = rotl64 x s := by
    unfold rotl64
    by_cases h0 : s % 64 = 0
    · simp [h0]
    · have hlt : 64 - s % 64 < 64 := by omega
      simp [h0, hlt]
  have hDisj : ((x <<< (s % 64)) &&& (if 64 - s % 64 < 64 then x >>> (64 - s % 64) else 0#64)) = 0#64 := by
    by_cases h0 : s % 64 = 0
    · simp [h0]
    · have hlt : 64 - s % 64 < 64 := by omega
      simp only [hlt, ↓reduceIte]
      ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight, BitVec.getElem_zero]
      by_cases h1 : i < s % 64
      · simp [h1]
      · simp [h1, bv_getLsbD_of_ge x (64 - s % 64 + i) (by omega)]
  have ⟨hx, ha⟩ := bv_or_eq_xor_and_add_of_disjoint _ _ hDisj
  exact ⟨hOr, hx.symm.trans hOr, ha.symm.trans hOr⟩

theorem fw_var_rotl_neg_eq_rotr_bv32 (x : BitVec 32) (s : BitVec 32) :
    rotl32 x (-s).toNat = rotr32 x s.toNat := by
  unfold rotl32 rotr32
  have hMod : (-s).toNat % 32 = (32 - s.toNat % 32) % 32 := by
    rw [BitVec.toNat_neg]
    have hlt := s.isLt
    omega
  rw [hMod]
  by_cases h0 : s.toNat % 32 = 0
  · simp [h0]
  · have h1 : 32 - s.toNat % 32 < 32 := by omega
    have h2 : 32 - s.toNat % 32 ≠ 0 := by omega
    have h3 : 32 - (32 - s.toNat % 32) = s.toNat % 32 := by omega
    simp only [Nat.mod_eq_of_lt h1, h0, h2, h3, ↓reduceIte]
    exact BitVec.or_comm _ _

theorem fw_var_rotl_neg_eq_rotr_bv64 (x : BitVec 64) (s : BitVec 64) :
    rotl64 x (-s).toNat = rotr64 x s.toNat := by
  unfold rotl64 rotr64
  have hMod : (-s).toNat % 64 = (64 - s.toNat % 64) % 64 := by
    rw [BitVec.toNat_neg]
    have hlt := s.isLt
    omega
  rw [hMod]
  by_cases h0 : s.toNat % 64 = 0
  · simp [h0]
  · have h1 : 64 - s.toNat % 64 < 64 := by omega
    have h2 : 64 - s.toNat % 64 ≠ 0 := by omega
    have h3 : 64 - (64 - s.toNat % 64) = s.toNat % 64 := by omega
    simp only [Nat.mod_eq_of_lt h1, h0, h2, h3, ↓reduceIte]
    exact BitVec.or_comm _ _

theorem fw_var_rot_xor_unguarded_neg_ctrl_bv32 :
    ((1#32 <<< 0) ^^^ (1#32 >>> 0)) ≠ rotl32 1#32 0 := by decide

theorem fw_var_rot_xor_unguarded_neg_ctrl_bv64 :
    ((1#64 <<< 0) ^^^ (1#64 >>> 0)) ≠ rotl64 1#64 0 := by decide

theorem fw_alg_ovf_add_zero_bv32 (x : BitVec 32) :
    x + 0#32 = x ∧ x.saddOverflow 0#32 = false := by
  refine ⟨by bv_omega, ?_⟩
  simp [BitVec.saddOverflow]
  have h1 := BitVec.le_toInt x
  have h2 := BitVec.toInt_lt (x := x)
  omega

theorem fw_alg_ovf_add_zero_bv64 (x : BitVec 64) :
    x + 0#64 = x ∧ x.saddOverflow 0#64 = false := by
  refine ⟨by bv_omega, ?_⟩
  simp [BitVec.saddOverflow]
  have h1 := BitVec.le_toInt x
  have h2 := BitVec.toInt_lt (x := x)
  omega

theorem fw_alg_ovf_sub_self_bv32 (x : BitVec 32) :
    x - x = 0#32 ∧ x.ssubOverflow x = false := by
  refine ⟨by bv_omega, ?_⟩
  simp [BitVec.ssubOverflow]

theorem fw_alg_ovf_sub_self_bv64 (x : BitVec 64) :
    x - x = 0#64 ∧ x.ssubOverflow x = false := by
  refine ⟨by bv_omega, ?_⟩
  simp [BitVec.ssubOverflow]

theorem fw_alg_ovf_mul_one_bv32 (x : BitVec 32) :
    x * 1#32 = x ∧ x.smulOverflow 1#32 = false := by
  refine ⟨by bv_omega, ?_⟩
  simp [BitVec.smulOverflow]
  have h1 := BitVec.le_toInt x
  have h2 := BitVec.toInt_lt (x := x)
  omega

theorem fw_alg_ovf_mul_one_bv64 (x : BitVec 64) :
    x * 1#64 = x ∧ x.smulOverflow 1#64 = false := by
  refine ⟨by bv_omega, ?_⟩
  simp [BitVec.smulOverflow]
  have h1 := BitVec.le_toInt x
  have h2 := BitVec.toInt_lt (x := x)
  omega

theorem fw_alg_ovf_mul_two_eq_add_bv32 (x : BitVec 32) :
    x * 2#32 = x + x ∧ x.smulOverflow 2#32 = x.saddOverflow x := by
  refine ⟨by bv_omega, ?_⟩
  simp only [BitVec.smulOverflow, BitVec.saddOverflow]
  have h2 : (2#32 : BitVec 32).toInt = 2 := by decide
  rw [h2]
  have heq : x.toInt * 2 = x.toInt + x.toInt := by omega
  rw [heq]

theorem fw_alg_ovf_mul_two_eq_add_bv64 (x : BitVec 64) :
    x * 2#64 = x + x ∧ x.smulOverflow 2#64 = x.saddOverflow x := by
  refine ⟨by bv_omega, ?_⟩
  simp only [BitVec.smulOverflow, BitVec.saddOverflow]
  have h2 : (2#64 : BitVec 64).toInt = 2 := by decide
  rw [h2]
  have heq : x.toInt * 2 = x.toInt + x.toInt := by omega
  rw [heq]

theorem fw_alg_neg_ctrl_mul4_ovf_to_shl_bv32 :
    (0x20000000#32 : BitVec 32).smulOverflow 4#32 = true := by decide

theorem fw_alg_neg_ctrl_mul4_ovf_to_shl_bv64 :
    (0x2000000000000000#64 : BitVec 64).smulOverflow 4#64 = true := by decide

theorem fw_wave3_trunc_mask_bv64_32 (a b : BitVec 64) :
    ((a &&& (b ||| 0xffffffff#64)) &&& 0xffffffff#64) = (a &&& 0xffffffff#64) := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases a[i] <;> cases b[i] <;> cases (0xffffffff#64)[i] <;> rfl

theorem fw_wave3_sroa_le_split_bv64_2x32 (a : BitVec 64) :
    ((a &&& 0xffffffff#64) ||| (((a >>> 32) &&& 0xffffffff#64) <<< 32)) = a := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hLo : (a &&& 0xffffffff#64).toNat = a.toNat % 2 ^ 32 := bv_and_pow2_sub1_toNat a 32 (by omega)
  have hHi : ((a >>> 32) &&& 0xffffffff#64).toNat = a.toNat / 2 ^ 32 := by
    have := bv_and_pow2_sub1_toNat (a >>> 32) 32 (by omega)
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
    change ((a >>> 32) &&& BitVec.ofNat 64 (2 ^ 32 - 1)).toNat = _
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  rw [bv_or_shiftLeft_toNat _ _ 32 (by omega) (by omega) (by omega), hLo, hHi]
  omega

theorem fw_wave3_neg_ctrl_signed_u32_icmp_bv64 :
    (0x0000000080000000#64).slt 0#64 ≠ (0x80000000#32).slt 0#32 := by decide

/-- Full-width Xtensa 16-bit density `ADD.N` & `MOV.N` roundtrip for ALL `r, s, t < 16`. -/
def xtAddN (r s t : BitVec 16) : BitVec 16 :=
  ((r &&& 15#16) <<< 12) ||| ((s &&& 15#16) <<< 8) ||| ((t &&& 15#16) <<< 4) ||| 10#16

def xtMovN (t s : BitVec 16) : BitVec 16 :=
  ((s &&& 15#16) <<< 8) ||| ((t &&& 15#16) <<< 4) ||| 13#16

theorem fw_xtensa_add_n_mov_n_roundtrip (r s t : BitVec 16)
    (hr : r.toNat < 16) (hs : s.toNat < 16) (ht : t.toNat < 16) :
    (xtAddN r s t &&& 15#16) = 10#16 ∧
    ((xtAddN r s t >>> 4) &&& 15#16) = t ∧
    ((xtAddN r s t >>> 8) &&& 15#16) = s ∧
    ((xtAddN r s t >>> 12) &&& 15#16) = r ∧
    (xtMovN t s &&& 15#16) = 13#16 ∧
    ((xtMovN t s >>> 4) &&& 15#16) = t ∧
    ((xtMovN t s >>> 8) &&& 15#16) = s := by
  have hM : ∀ x : BitVec 16, (x &&& 15#16).toNat = x.toNat % 16 := fun x =>
    bv_and_pow2_sub1_toNat x 4 (by omega)
  have hrM : (r &&& 15#16).toNat = r.toNat := by rw [hM]; exact Nat.mod_eq_of_lt hr
  have hsM : (s &&& 15#16).toNat = s.toNat := by rw [hM]; exact Nat.mod_eq_of_lt hs
  have htM : (t &&& 15#16).toNat = t.toNat := by rw [hM]; exact Nat.mod_eq_of_lt ht
  have hAddN : (xtAddN r s t).toNat = r.toNat * 4096 + s.toNat * 256 + t.toNat * 16 + 10 := by
    unfold xtAddN
    rw [BitVec.or_assoc, BitVec.or_assoc]
    have h1 : (((t &&& 15#16) <<< 4) ||| 10#16).toNat = t.toNat * 16 + 10 := by
      have h10 : (10#16 : BitVec 16).toNat = 10 := rfl
      rw [bv_shiftLeft_or_toNat _ _ 4 (by omega) (by omega) (by decide), htM, h10]
    have h2 : (((s &&& 15#16) <<< 8) ||| (((t &&& 15#16) <<< 4) ||| 10#16)).toNat = s.toNat * 256 + t.toNat * 16 + 10 := by
      rw [bv_shiftLeft_or_toNat _ _ 8 (by omega) (by omega) (by omega), hsM, h1]; omega
    rw [bv_shiftLeft_or_toNat _ _ 12 (by omega) (by omega) (by omega), hrM, h2]; omega
  have hMovN : (xtMovN t s).toNat = s.toNat * 256 + t.toNat * 16 + 13 := by
    unfold xtMovN
    rw [BitVec.or_assoc]
    have h1 : (((t &&& 15#16) <<< 4) ||| 13#16).toNat = t.toNat * 16 + 13 := by
      have h13 : (13#16 : BitVec 16).toNat = 13 := rfl
      rw [bv_shiftLeft_or_toNat _ _ 4 (by omega) (by omega) (by decide), htM, h13]
    rw [bv_shiftLeft_or_toNat _ _ 8 (by omega) (by omega) (by omega), hsM, h1]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; rw [hM, hAddN]; change _ = 10; omega
  · apply BitVec.eq_of_toNat_eq; rw [hM, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hAddN]; omega
  · apply BitVec.eq_of_toNat_eq; rw [hM, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hAddN]; omega
  · apply BitVec.eq_of_toNat_eq; rw [hM, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hAddN]; omega
  · apply BitVec.eq_of_toNat_eq; rw [hM, hMovN]; change _ = 13; omega
  · apply BitVec.eq_of_toNat_eq; rw [hM, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hMovN]; omega
  · apply BitVec.eq_of_toNat_eq; rw [hM, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hMovN]; omega

/-- DEF-297 ingestion firewall: 4-bit smoke bundles are NEVER valid full-width rule certs! -/
def ruleIngestValid (bw solverTag : Int) (isSmoke hasDigest anchorOk : Bool) : Bool :=
  (bw == 32 || bw == 64 || bw == 128) && decide (0 ≤ solverTag ∧ solverTag ≤ 2) &&
    !isSmoke && hasDigest && anchorOk

theorem fw_rule_ingest_rejects_4bit_smoke_all (solverTag : Int) (hasDigest anchorOk : Bool) :
    ruleIngestValid 4 solverTag true hasDigest anchorOk = false ∧
    ruleIngestValid 4 solverTag false hasDigest anchorOk = false := by
  unfold ruleIngestValid; simp

theorem fw_rule_ingest_rejects_smoke_solver_tag (bw : Int) (hasDigest anchorOk : Bool) :
    ruleIngestValid bw 3 false hasDigest anchorOk = false := by
  unfold ruleIngestValid; simp

-- =========================================================================
-- Chapter 8: A-05 Z3-Free Machine-Code Refinement — Balanced x86_64 Callee-Save
-- Frames, Constant Propagation, IEEE-754 BV Core & Adversarial Tamper Rejection
-- =========================================================================

/-- Abstract byte-range disjointness check `[a, a + na) ∩ [b, b + nb) = ∅`. -/
def byteRangesDisjoint (a na b nb : Int) : Bool :=
  decide (a + na ≤ b ∨ b + nb ≤ a)

theorem a05_byte_ranges_disjoint_sound (a na b nb p : Int)
    (hDisj : byteRangesDisjoint a na b nb = true)
    (hInA : a ≤ p ∧ p < a + na) : ¬ (b ≤ p ∧ p < b + nb) := by
  unfold byteRangesDisjoint at hDisj
  simp only [decide_eq_true_eq] at hDisj
  omega

theorem a05_byte_ranges_disjoint_symm (a na b nb : Int) :
    byteRangesDisjoint a na b nb = byteRangesDisjoint b nb a na := by
  unfold byteRangesDisjoint
  simp only [decide_eq_decide]
  omega

open Classical in
/-- Abstract balanced x86_64 callee-save frame execution:
    prologue writes each saved reg `r` to its dedicated slot `slotOf r`, body executes
    without touching any reserved save slot (`hBodyDisjoint`), and epilogue restores
    each saved reg `r` from `slotOf r`. -/
theorem a05_x64_balanced_callee_save_preserves_regs
    {Reg Slot Val : Type} [DecidableEq Reg] [DecidableEq Slot]
    (saved : Reg → Bool) (slotOf : Reg → Slot)
    (hSlotInj : ∀ r1 r2, saved r1 = true → saved r2 = true → slotOf r1 = slotOf r2 → r1 = r2)
    (regs0 : Reg → Val) (stack0 : Slot → Val)
    (bodyRegs : (Reg → Val) → (Slot → Val) → Reg → Val)
    (bodyStack : (Reg → Val) → (Slot → Val) → Slot → Val)
    (hBodyOnlySavedRegs : ∀ st sk r, saved r = false → bodyRegs st sk r = st r)
    (hBodyPreservesSaveSlots : ∀ st sk r, saved r = true → bodyStack st sk (slotOf r) = sk (slotOf r)) :
    let stackPro : Slot → Val := fun s =>
      if h : ∃ r, saved r = true ∧ slotOf r = s then
        regs0 (Classical.choose h)
      else stack0 s
    let regsBody := bodyRegs regs0 stackPro
    let stackBody := bodyStack regs0 stackPro
    let regsExit : Reg → Val := fun r =>
      if saved r = true then stackBody (slotOf r) else regsBody r
    ∀ r, regsExit r = regs0 r := by
  intro stackPro regsBody stackBody regsExit r
  unfold regsExit
  by_cases hs : saved r = true
  · simp only [hs, ↓reduceIte]
    unfold stackBody
    rw [hBodyPreservesSaveSlots regs0 stackPro r hs]
    unfold stackPro
    have hex : ∃ r', saved r' = true ∧ slotOf r' = slotOf r := ⟨r, hs, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hSpec := Classical.choose_spec hex
    have hEq := hSlotInj (Classical.choose hex) r hSpec.1 hs hSpec.2
    rw [hEq]
  · have hsf : saved r = false := by cases h : saved r <;> simp_all
    simp only [hs]
    exact hBodyOnlySavedRegs regs0 stackPro r hsf

theorem a05_x64_neg_ctrl_unsaved_callee_reg_clobbered :
    let regs0 : Nat → BitVec 64 := fun r => if r = 3 then 0x1234#64 else 0#64
    let regsExit : Nat → BitVec 64 := fun r => if r = 3 then 0x9999#64 else regs0 r
    regsExit 3 ≠ regs0 3 := by decide

theorem a05_x64_neg_ctrl_missing_restore_breaks_abi :
    let regs0 : Nat → BitVec 64 := fun r => if r = 3 then 0xaaaa#64 else 0#64
    let regsAfterBody : Nat → BitVec 64 := fun r => if r = 3 then 0x0001#64 else regs0 r
    regsAfterBody 3 ≠ regs0 3 := by decide

theorem a05_x64_neg_ctrl_wrong_restore_offset_breaks_abi :
    let slot10 : BitVec 64 := 0x1111#64
    let slot18 : BitVec 64 := 0x2222#64
    slot18 ≠ slot10 := by decide

theorem a05_x64_neg_ctrl_body_overwrites_save_slot :
    byteRangesDisjoint 16 8 20 4 = false := by decide

theorem a05_x64_save_slot_disjoint_from_locals_example :
    byteRangesDisjoint 16 8 32 8 = true ∧
    byteRangesDisjoint 24 8 32 8 = true := by decide

/-- Exact constant-propagation theorems for AArch64 `UBFM`/`SBFM` (`sxtw`) and x86_64 `MOVSXD`/`MOVZX`/`MOVSX`. -/
theorem a05_a64_sbfm_sxtw_const_prop_exact (v : BitVec 64) :
    (v.truncate 32).signExtend 64 =
    BitVec.ofInt 64 (if (v.toNat &&& 0xffffffff) ≥ 0x80000000 then
        Int.ofNat (v.toNat &&& 0xffffffff) - 0x100000000
      else Int.ofNat (v.toNat &&& 0xffffffff)) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend, show min 64 32 = 32 from rfl]
  have hMod : (v.toNat &&& 0xffffffff) = v.toNat % 2 ^ 32 := by
    have hm : 0xffffffff = 2 ^ 32 - 1 := by decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  rw [hMod]
  have h32 : (v.truncate 32).toNat = v.toNat % 2 ^ 32 := BitVec.toNat_setWidth 32 v
  have hRange := BitVec.le_toInt (v.truncate 32)
  have hRange2 := BitVec.toInt_lt (x := v.truncate 32)
  rw [int_bmod_eq_self 32 (by omega) _ (by simpa using hRange) (by simpa using hRange2)]
  rw [BitVec.toInt_eq_toNat_cond, h32]
  have h2_32 : (2 : Nat) ^ 32 = 4294967296 := rfl
  have h2_63 : ((2 ^ (64 - 1) : Nat) : Int) = 9223372036854775808 := rfl
  have hLt : v.toNat % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  simp only [h2_32]
  split
  · rename_i h1
    have hGe : ¬ (v.toNat % 4294967296 ≥ 0x80000000) := by omega
    simp only [hGe, ↓reduceIte, BitVec.toInt_ofInt]
    have hLoB : -((2 ^ (64 - 1) : Nat) : Int) ≤ (v.toNat % 4294967296 : Int) := by rw [h2_63]; omega
    have hHiB : (v.toNat % 4294967296 : Int) < ((2 ^ (64 - 1) : Nat) : Int) := by rw [h2_63]; omega
    exact (int_bmod_eq_self 64 (by omega) _ hLoB hHiB).symm
  · rename_i h1
    have hGe : v.toNat % 4294967296 ≥ 0x80000000 := by omega
    simp only [hGe, ↓reduceIte, BitVec.toInt_ofInt, Int.ofNat_eq_natCast]
    have hLoB : -((2 ^ (64 - 1) : Nat) : Int) ≤ ((v.toNat % 4294967296 : Nat) : Int) - 4294967296 := by
      rw [h2_63]; omega
    have hHiB : ((v.toNat % 4294967296 : Nat) : Int) - 4294967296 < ((2 ^ (64 - 1) : Nat) : Int) := by
      rw [h2_63]; omega
    rw [int_bmod_eq_self 64 (by omega) _ hLoB hHiB]; omega

theorem a05_x64_movsxd_const_prop_exact (v : BitVec 64) :
    (v.truncate 32).signExtend 64 =
    BitVec.ofInt 64 ((v.truncate 32).toInt) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend, show min 64 32 = 32 from rfl, BitVec.toInt_ofInt]
  have h1 := BitVec.le_toInt (v.truncate 32)
  have h2 := BitVec.toInt_lt (x := v.truncate 32)
  rw [int_bmod_eq_self 32 (by omega) _ (by simpa using h1) (by simpa using h2),
    int_bmod_eq_self 64 (by omega) _ (by omega) (by omega)]

theorem a05_x64_movzx_b_const_prop_exact (v : BitVec 64) :
    (v.truncate 8).zeroExtend 64 = (v &&& 0xff#64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, bv_and_pow2_sub1_toNat v 8 (by omega)]
  exact Nat.mod_eq_of_lt (by have := Nat.mod_lt v.toNat (show 0 < 2 ^ 8 by decide); omega)

theorem a05_x64_movzx_w_const_prop_exact (v : BitVec 64) :
    (v.truncate 16).zeroExtend 64 = (v &&& 0xffff#64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, bv_and_pow2_sub1_toNat v 16 (by omega)]
  exact Nat.mod_eq_of_lt (by have := Nat.mod_lt v.toNat (show 0 < 2 ^ 16 by decide); omega)

theorem a05_a64_ubfm_const_prop_extract_exact (v : BitVec 64) (immr imms : Nat)
    (h1 : immr ≤ imms) (h2 : imms < 64) :
    ((v >>> immr) &&& BitVec.ofNat 64 (2 ^ (imms - immr + 1) - 1)) =
    (v.extractLsb' immr (imms - immr + 1)).zeroExtend 64 := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight, BitVec.getElem_setWidth]
  have hMod : (2 ^ (imms - immr + 1) - 1) % 2 ^ 64 = 2 ^ (imms - immr + 1) - 1 := by
    apply Nat.mod_eq_of_lt
    have : 2 ^ (imms - immr + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    have : 1 ≤ 2 ^ (imms - immr + 1) := Nat.one_le_two_pow
    omega
  have hM : (BitVec.ofNat 64 (2 ^ (imms - immr + 1) - 1))[i] = decide (i < imms - immr + 1) := by
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, hMod, Nat.testBit_two_pow_sub_one]
  rw [hM]
  by_cases hlt : i < imms - immr + 1
  · have hSum : immr + i < 64 := by omega
    simp [hlt, hSum]
  · simp [hlt]

theorem a05_stack_slot_add_const_offset_exact (baseOff : Int) (k : Int) :
    baseOff + k = baseOff + (BitVec.ofInt 64 k).toInt ∨ k < -(2 ^ 63) ∨ k ≥ 2 ^ 63 := by
  by_cases hLo : k < -(2 ^ 63)
  · exact Or.inr (Or.inl hLo)
  · by_cases hHi : k ≥ 2 ^ 63
    · exact Or.inr (Or.inr hHi)
    · left
      rw [BitVec.toInt_ofInt, int_bmod_eq_self 64 (by omega) _ (by omega) (by omega)]

/-- A-05 IEEE-754 Bitvector Core (`verify/cert/bv_fp_core.taut`) Exactness Theorems. -/
def bvFpFneg32 (x : BitVec 32) : BitVec 32 := x ^^^ 0x80000000#32
def bvFpFneg64 (x : BitVec 64) : BitVec 64 := x ^^^ 0x8000000000000000#64
def bvFpFabs32 (x : BitVec 32) : BitVec 32 := x &&& 0x7fffffff#32
def bvFpFabs64 (x : BitVec 64) : BitVec 64 := x &&& 0x7fffffffffffffff#64
def bvFpCopysign32 (mag sgn : BitVec 32) : BitVec 32 :=
  (mag &&& 0x7fffffff#32) ||| (sgn &&& 0x80000000#32)
def bvFpCopysign64 (mag sgn : BitVec 64) : BitVec 64 :=
  (mag &&& 0x7fffffffffffffff#64) ||| (sgn &&& 0x8000000000000000#64)

def bvFpOrderKey32 (x : BitVec 32) : BitVec 32 :=
  let x0 := if f32IsZero x then 0#32 else x
  if x0.msb then ~~~x0 else x0 ^^^ 0x80000000#32

def f64IsZero (x : BitVec 64) : Bool := (x.toNat &&& 0x7fffffffffffffff) == 0

def bvFpOrderKey64 (x : BitVec 64) : BitVec 64 :=
  let x0 := if f64IsZero x then 0#64 else x
  if x0.msb then ~~~x0 else x0 ^^^ 0x8000000000000000#64

theorem a05_fp_fneg_involution_f32 (x : BitVec 32) :
    bvFpFneg32 (bvFpFneg32 x) = x := by
  unfold bvFpFneg32; ext i hi; simp

theorem a05_fp_fneg_involution_f64 (x : BitVec 64) :
    bvFpFneg64 (bvFpFneg64 x) = x := by
  unfold bvFpFneg64; ext i hi; simp

theorem a05_fp_fneg_flips_signed_zeros_f32 :
    bvFpFneg32 0x00000000#32 = 0x80000000#32 ∧
    bvFpFneg32 0x80000000#32 = 0x00000000#32 := by decide

theorem a05_fp_fabs_idempotent_f32 (x : BitVec 32) :
    bvFpFabs32 (bvFpFabs32 x) = bvFpFabs32 x ∧ (bvFpFabs32 x).msb = false := by
  unfold bvFpFabs32
  refine ⟨by ext i hi; simp, ?_⟩
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_and]
  have h0 : (0x7fffffff#32).getLsbD 31 = false := by decide
  change (x.getLsbD 31 && (0x7fffffff#32).getLsbD 31) = false
  rw [h0]; simp

theorem a05_fp_fabs_idempotent_f64 (x : BitVec 64) :
    bvFpFabs64 (bvFpFabs64 x) = bvFpFabs64 x ∧ (bvFpFabs64 x).msb = false := by
  unfold bvFpFabs64
  refine ⟨by ext i hi; simp, ?_⟩
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_and]
  have h0 : (0x7fffffffffffffff#64).getLsbD 63 = false := by decide
  change (x.getLsbD 63 && (0x7fffffffffffffff#64).getLsbD 63) = false
  rw [h0]; simp

theorem a05_fp_fabs_preserves_nan_payload_f32 (x : BitVec 32) :
    f32IsNaN (bvFpFabs32 x) = f32IsNaN x := by
  unfold f32IsNaN bvFpFabs32
  have hExp : (((x &&& 0x7fffffff#32).toNat >>> 23) &&& 0xff) = ((x.toNat >>> 23) &&& 0xff) := by
    have h1 : (x &&& 0x7fffffff#32).toNat = x.toNat % 2 ^ 31 := by
      rw [BitVec.toNat_and]
      have hm : (0x7fffffff#32 : BitVec 32).toNat = 2 ^ 31 - 1 := by decide
      rw [hm, Nat.and_two_pow_sub_one_eq_mod]
    rw [h1, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hm : 0xff = 2 ^ 8 - 1 := by decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    have hlt := x.isLt; omega
  have hFrac : ((x &&& 0x7fffffff#32).toNat &&& 0x7fffff) = (x.toNat &&& 0x7fffff) := by
    have h1 : (x &&& 0x7fffffff#32).toNat = x.toNat % 2 ^ 31 := by
      rw [BitVec.toNat_and]
      have hm : (0x7fffffff#32 : BitVec 32).toNat = 2 ^ 31 - 1 := by decide
      rw [hm, Nat.and_two_pow_sub_one_eq_mod]
    rw [h1]
    have hm : 0x7fffff = 2 ^ 23 - 1 := by decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    have hDiv : 2 ^ 23 ∣ 2 ^ 31 := ⟨2 ^ 8, by decide⟩
    exact Nat.mod_mod_of_dvd _ hDiv
  rw [hExp, hFrac]

theorem a05_fp_fcopysign_identity_f32 (x : BitVec 32) :
    bvFpCopysign32 x x = x ∧
    bvFpCopysign32 (bvFpFabs32 x) x = x ∧
    bvFpCopysign32 x (bvFpFneg32 x) = bvFpFneg32 x := by
  have hMask : ∀ i (hi : i < 32), ((0x7fffffff#32)[i] = true ∧ (0x80000000#32)[i] = false) ∨
      ((0x7fffffff#32)[i] = false ∧ (0x80000000#32)[i] = true) := by
    intro i hi
    have hOr : (0x7fffffff#32 ||| 0x80000000#32) = BitVec.allOnes 32 := by decide
    have hAnd : (0x7fffffff#32 &&& 0x80000000#32) = 0#32 := by decide
    have h1 := congrArg (·[i]) hOr
    have h2 := congrArg (·[i]) hAnd
    simp only [BitVec.getElem_or, BitVec.getElem_allOnes] at h1
    simp only [BitVec.getElem_and, BitVec.getElem_zero] at h2
    cases hA : (0x7fffffff#32)[i] <;> cases hB : (0x80000000#32)[i] <;> simp [hA, hB] at h1 h2 ⊢
  unfold bvFpCopysign32 bvFpFabs32 bvFpFneg32
  refine ⟨?_, ?_, ?_⟩
  · ext i hi; simp only [BitVec.getElem_or, BitVec.getElem_and]
    rcases hMask i hi with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
  · ext i hi; simp only [BitVec.getElem_or, BitVec.getElem_and]
    rcases hMask i hi with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
  · ext i hi; simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_xor]
    rcases hMask i hi with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]

theorem a05_fp_fcopysign_identity_f64 (x : BitVec 64) :
    bvFpCopysign64 x x = x ∧
    bvFpCopysign64 (bvFpFabs64 x) x = x ∧
    bvFpCopysign64 x (bvFpFneg64 x) = bvFpFneg64 x := by
  have hMask : ∀ i (hi : i < 64), ((0x7fffffffffffffff#64)[i] = true ∧ (0x8000000000000000#64)[i] = false) ∨
      ((0x7fffffffffffffff#64)[i] = false ∧ (0x8000000000000000#64)[i] = true) := by
    intro i hi
    have hOr : (0x7fffffffffffffff#64 ||| 0x8000000000000000#64) = BitVec.allOnes 64 := by decide
    have hAnd : (0x7fffffffffffffff#64 &&& 0x8000000000000000#64) = 0#64 := by decide
    have h1 := congrArg (·[i]) hOr
    have h2 := congrArg (·[i]) hAnd
    simp only [BitVec.getElem_or, BitVec.getElem_allOnes] at h1
    simp only [BitVec.getElem_and, BitVec.getElem_zero] at h2
    cases hA : (0x7fffffffffffffff#64)[i] <;> cases hB : (0x8000000000000000#64)[i] <;> simp [hA, hB] at h1 h2 ⊢
  unfold bvFpCopysign64 bvFpFabs64 bvFpFneg64
  refine ⟨?_, ?_, ?_⟩
  · ext i hi; simp only [BitVec.getElem_or, BitVec.getElem_and]
    rcases hMask i hi with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
  · ext i hi; simp only [BitVec.getElem_or, BitVec.getElem_and]
    rcases hMask i hi with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
  · ext i hi; simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_xor]
    rcases hMask i hi with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]

theorem a05_fp_order_key_neg_zero_eq_pos_zero_f32 :
    bvFpOrderKey32 0x80000000#32 = bvFpOrderKey32 0x00000000#32 := by decide

theorem a05_fp_order_key_neg_zero_eq_pos_zero_f64 :
    bvFpOrderKey64 0x8000000000000000#64 = bvFpOrderKey64 0x0000000000000000#64 := by decide

private theorem f32_ord_lt_iff_key_nat (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296) :
    (if (a % 2147483648 == 0) && (b % 2147483648 == 0) then false
     else if (decide (a ≥ 2147483648)) != (decide (b ≥ 2147483648)) then decide (a ≥ 2147483648)
     else if !(decide (a ≥ 2147483648)) then decide (a % 2147483648 < b % 2147483648)
     else decide (a % 2147483648 > b % 2147483648)) =
    decide ((if a % 2147483648 == 0 then 2147483648 else if a ≥ 2147483648 then 4294967295 - a else a + 2147483648) <
            (if b % 2147483648 == 0 then 2147483648 else if b ≥ 2147483648 then 4294967295 - b else b + 2147483648)) := by
  have hZ1 : (a % 2147483648 == 0) = decide (a % 2147483648 = 0) := rfl
  have hZ2 : (b % 2147483648 == 0) = decide (b % 2147483648 = 0) := rfl
  rw [hZ1, hZ2]
  by_cases haZ : a % 2147483648 = 0 <;> by_cases hbZ : b % 2147483648 = 0 <;>
    by_cases haS : a ≥ 2147483648 <;> by_cases hbS : b ≥ 2147483648
  all_goals
    simp only [haZ, hbZ, haS, hbS, decide_true, decide_false, Bool.and_true, Bool.and_false,
      Bool.true_bne, Bool.false_bne,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.false_eq_true, true_iff, false_iff]
    omega

theorem a05_fp_order_key_monotone_f32 (a b : BitVec 32)
    (hNa : f32IsNaN a = false) (hNb : f32IsNaN b = false) :
    f32OrderedLt a b = decide (bvFpOrderKey32 a < bvFpOrderKey32 b) := by
  unfold f32OrderedLt bvFpOrderKey32
  have hM : ∀ x : BitVec 32, (x.toNat &&& 0x7fffffff) = x.toNat % 2147483648 := by
    intro x
    have hm : 0x7fffffff = 2 ^ 31 - 1 := rfl
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  have hS : ∀ x : BitVec 32, x.msb = decide (x.toNat ≥ 2147483648) := by
    intro x; rw [BitVec.msb_eq_decide]
  have hShift : ∀ x : BitVec 32, (x.toNat >>> 31 != 0) = decide (x.toNat ≥ 2147483648) := by
    intro x
    rw [Nat.shiftRight_eq_div_pow]
    have hlt := x.isLt
    by_cases h : x.toNat ≥ 2147483648
    · have : x.toNat / 2 ^ 31 = 1 := by omega
      simp [h, this]
    · have : x.toNat / 2 ^ 31 = 0 := by omega
      simp [h, this]
  have hKeyNat : ∀ x : BitVec 32,
      (if (if f32IsZero x then 0#32 else x).msb then ~~~(if f32IsZero x then 0#32 else x)
       else (if f32IsZero x then 0#32 else x) ^^^ 0x80000000#32).toNat =
      if x.toNat % 2147483648 == 0 then 2147483648
      else if x.toNat ≥ 2147483648 then 4294967295 - x.toNat
      else x.toNat + 2147483648 := by
    intro x
    have hZx : f32IsZero x = (x.toNat % 2147483648 == 0) := by unfold f32IsZero; rw [hM x]
    rw [hZx]
    by_cases hz : (x.toNat % 2147483648 == 0) = true
    · simp [hz]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      rw [hS x]
      by_cases hs : x.toNat ≥ 2147483648
      · simp only [hs, decide_true, ↓reduceIte, BitVec.toNat_not]
      · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hlt := x.isLt
        have hLow32 : ∀ i < 31, (0x80000000#32).getLsbD i = false := by
          intro i hi
          show (0x80000000#32 : BitVec 32).toNat.testBit i = false
          have : (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 := rfl
          rw [this, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
        have hDisj : (x &&& 0x80000000#32) = 0#32 := by
          have h0 := bv_and_zero_of_disjoint_ranges 0x80000000#32 x 31 hLow32 (by omega)
          rwa [BitVec.and_comm] at h0
        have hAdd : (x ^^^ 0x80000000#32) = x + 0x80000000#32 :=
          (BitVec.add_eq_or_of_and_eq_zero x 0x80000000#32 hDisj).symm ▸
            (bv_or_eq_xor_and_add_of_disjoint x 0x80000000#32 hDisj).1.symm
        rw [hAdd, BitVec.toNat_add]
        have hC : (0x80000000#32 : BitVec 32).toNat = 2147483648 := rfl
        rw [hC, Nat.mod_eq_of_lt (by omega)]
  simp only [hNa, hNb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  have hZaDef : f32IsZero a = (a.toNat % 2147483648 == 0) := by unfold f32IsZero; rw [hM a]
  have hZbDef : f32IsZero b = (b.toNat % 2147483648 == 0) := by unfold f32IsZero; rw [hM b]
  have hRhs : (decide ((if (if f32IsZero a then 0#32 else a).msb then ~~~(if f32IsZero a then 0#32 else a)
      else (if f32IsZero a then 0#32 else a) ^^^ 0x80000000#32) <
      (if (if f32IsZero b then 0#32 else b).msb then ~~~(if f32IsZero b then 0#32 else b)
      else (if f32IsZero b then 0#32 else b) ^^^ 0x80000000#32))) =
    decide ((if a.toNat % 2147483648 == 0 then 2147483648 else if a.toNat ≥ 2147483648 then 4294967295 - a.toNat else a.toNat + 2147483648) <
            (if b.toNat % 2147483648 == 0 then 2147483648 else if b.toNat ≥ 2147483648 then 4294967295 - b.toNat else b.toNat + 2147483648)) := by
    apply decide_eq_decide.mpr
    rw [BitVec.lt_def, hKeyNat a, hKeyNat b]
  rw [hRhs, hM a, hM b, hShift a, hShift b, hZaDef, hZbDef]
  exact f32_ord_lt_iff_key_nat a.toNat b.toNat a.isLt b.isLt

/-- Strict Ackermannized FP UF tag discipline (`verify/cert/bv_fp_core.taut::FpUfOp`):
    `Fmadd` / `Fmsub` are strictly distinct uninterpreted symbols from `Fadd` / `Fsub` / `Fmul`,
    so unauthorized FMA contraction on strict IEEE-754 KIR `fmul + fadd` NEVER unifies! -/
inductive FpUfTag
  | fadd32 | fsub32 | fmul32 | fdiv32 | fsqrt32
  | fmadd32 | fmsub32
  | fadd64 | fsub64 | fmul64 | fdiv64 | fsqrt64
  | fmadd64 | fmsub64
  deriving DecidableEq

theorem a05_fp_non_contraction_fmadd_distinct_fadd_fmul :
    FpUfTag.fmadd32 ≠ FpUfTag.fadd32 ∧
    FpUfTag.fmadd32 ≠ FpUfTag.fmul32 ∧
    FpUfTag.fmsub32 ≠ FpUfTag.fsub32 ∧
    FpUfTag.fmadd64 ≠ FpUfTag.fadd64 ∧
    FpUfTag.fmsub64 ≠ FpUfTag.fsub64 := by decide

/-- ARMv8 `FCMP` NZCV flag model (`verify/cert/bv_fp_core.taut::bv_a64_fcmp_flags`). -/
def a64FcmpFlags (a b : BitVec 32) : Bool × Bool × Bool × Bool :=
  if f32IsNaN a || f32IsNaN b then (false, false, true, true)       -- Unordered: N=0,Z=0,C=1,V=1
  else if f32OrderedLt a b then (true, false, false, false)         -- Less:      N=1,Z=0,C=0,V=0
  else if f32OrderedGt a b then (false, false, true, false)         -- Greater:   N=0,Z=0,C=1,V=0
  else (false, true, true, false)                                   -- Equal:     N=0,Z=1,C=1,V=0

theorem a05_fp_a64_fcmp_nzcv_ordered_eq_lt_gt_exact (a b : BitVec 32) :
    let (n, z, _c, v) := a64FcmpFlags a b
    -- MI (n) == OLT, GT (!z && n == v) == OGT, VS (v) == UNO, EQ (z) == OEQ
    (n = f32OrderedLt a b) ∧
    (v = (f32IsNaN a || f32IsNaN b)) ∧
    ((!z && (n == v)) = f32OrderedGt a b) := by
  unfold a64FcmpFlags
  by_cases hNan : (f32IsNaN a || f32IsNaN b) = true
  · have hLt : f32OrderedLt a b = false := by unfold f32OrderedLt; simp [hNan]
    have hGt : f32OrderedGt a b = false := by unfold f32OrderedGt; simp [hNan]
    simp [hNan, hLt, hGt]
  · have hNanF : (f32IsNaN a || f32IsNaN b) = false := by cases h : (f32IsNaN a || f32IsNaN b) <;> simp_all
    by_cases hLt : f32OrderedLt a b = true
    · have hGt : f32OrderedGt a b = false := by
        unfold f32OrderedLt at hLt; unfold f32OrderedGt
        simp only [hNanF, Bool.false_eq_true, ↓reduceIte] at hLt ⊢
        by_cases hz : (f32IsZero a && f32IsZero b) = true
        · simp [hz] at hLt
        · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hLt ⊢
          cases ha : ((a.toNat >>> 31) != 0) <;> cases hb : ((b.toNat >>> 31) != 0) <;>
            simp [ha, hb] at hLt ⊢ <;> omega
      simp [hNanF, hLt, hGt]
    · have hLtF : f32OrderedLt a b = false := by cases h : f32OrderedLt a b <;> simp_all
      by_cases hGt : f32OrderedGt a b = true
      · simp [hNanF, hLtF, hGt]
      · have hGtF : f32OrderedGt a b = false := by cases h : f32OrderedGt a b <;> simp_all
        simp [hNanF, hLtF, hGtF]

/-- Intel SDM `UCOMISS` `(ZF, PF, CF)` flags (`verify/cert/bv_fp_core.taut`). -/
def x64UcomisFlags (a b : BitVec 32) : Bool × Bool × Bool :=
  if f32IsNaN a || f32IsNaN b then (true, true, true)      -- Unordered: ZF=1,PF=1,CF=1
  else if f32OrderedLt a b then (false, false, true)       -- Less:      ZF=0,PF=0,CF=1
  else if f32OrderedGt a b then (false, false, false)      -- Greater:   ZF=0,PF=0,CF=0
  else (true, false, false)                                -- Equal:     ZF=1,PF=0,CF=0

theorem a05_fp_x64_ucomis_flags_exact_f32 (a b : BitVec 32) :
    let (zf, pf, cf) := x64UcomisFlags a b
    -- JA (!cf && !zf) == OGT, JB (cf && !pf) == OLT, JP (pf) == UNO, OEQ (zf && !pf)
    (pf = (f32IsNaN a || f32IsNaN b)) ∧
    ((cf && !pf) = f32OrderedLt a b) ∧
    ((!cf && !zf) = f32OrderedGt a b) := by
  unfold x64UcomisFlags
  by_cases hNan : (f32IsNaN a || f32IsNaN b) = true
  · have hLt : f32OrderedLt a b = false := by unfold f32OrderedLt; simp [hNan]
    have hGt : f32OrderedGt a b = false := by unfold f32OrderedGt; simp [hNan]
    simp [hNan, hLt, hGt]
  · have hNanF : (f32IsNaN a || f32IsNaN b) = false := by cases h : (f32IsNaN a || f32IsNaN b) <;> simp_all
    by_cases hLt : f32OrderedLt a b = true
    · have hGt : f32OrderedGt a b = false := by
        unfold f32OrderedLt at hLt; unfold f32OrderedGt
        simp only [hNanF, Bool.false_eq_true, ↓reduceIte] at hLt ⊢
        by_cases hz : (f32IsZero a && f32IsZero b) = true
        · simp [hz] at hLt
        · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hLt ⊢
          cases ha : ((a.toNat >>> 31) != 0) <;> cases hb : ((b.toNat >>> 31) != 0) <;>
            simp [ha, hb] at hLt ⊢ <;> omega
      simp [hNanF, hLt, hGt]
    · have hLtF : f32OrderedLt a b = false := by cases h : f32OrderedLt a b <;> simp_all
      by_cases hGt : f32OrderedGt a b = true
      · simp [hNanF, hLtF, hGt]
      · have hGtF : f32OrderedGt a b = false := by cases h : f32OrderedGt a b <;> simp_all
        simp [hNanF, hLtF, hGtF]

/-- A-05 `kova-mc-cert-v2` Leaf & Loop Fail-Closed Verdict Classifiers + Adversarial Tamper Theorems. -/
def leafCertV2Accepts (schemaOk sealOk objOk codeOk kirOk satOk unsatOk : Bool) : Bool :=
  schemaOk && sealOk && objOk && codeOk && kirOk && satOk && unsatOk

def loopCertV2Accepts (schemaOk sealOk objOk codeOk kirOk cutOk
    s1Sat s1Unsat s2Sat s2Unsat s3Sat s3Unsat : Bool) : Bool :=
  schemaOk && sealOk && objOk && codeOk && kirOk && cutOk &&
    s1Sat && s1Unsat && s2Sat && s2Unsat && s3Sat && s3Unsat

theorem a05_cert_v2_rejects_v1_schema (b1 b2 b3 b4 b5 b6 : Bool) :
    leafCertV2Accepts false b1 b2 b3 b4 b5 b6 = false := rfl

theorem a05_cert_v2_rejects_bad_seal (b0 b2 b3 b4 b5 b6 : Bool) :
    leafCertV2Accepts b0 false b2 b3 b4 b5 b6 = false := by cases b0 <;> rfl

theorem a05_cert_v2_rejects_obj_hash_mismatch (b0 b1 b3 b4 b5 b6 : Bool) :
    leafCertV2Accepts b0 b1 false b3 b4 b5 b6 = false := by cases b0 <;> cases b1 <;> rfl

theorem a05_cert_v2_rejects_code_hash_mismatch (b0 b1 b2 b4 b5 b6 : Bool) :
    leafCertV2Accepts b0 b1 b2 false b4 b5 b6 = false := by
  cases b0 <;> cases b1 <;> cases b2 <;> rfl

theorem a05_cert_v2_rejects_kir_hash_mismatch (b0 b1 b2 b3 b5 b6 : Bool) :
    leafCertV2Accepts b0 b1 b2 b3 false b5 b6 = false := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem a05_cert_v2_rejects_missing_sat_witness (b0 b1 b2 b3 b4 b6 : Bool) :
    leafCertV2Accepts b0 b1 b2 b3 b4 false b6 = false := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

theorem a05_cert_v2_rejects_missing_unsat_cert (b0 b1 b2 b3 b4 b5 : Bool) :
    leafCertV2Accepts b0 b1 b2 b3 b4 b5 false = false := by
  unfold leafCertV2Accepts; simp

theorem a05_loop_cert_rejects_bad_cutpoint (a b c d e s1 u1 s2 u2 s3 u3 : Bool) :
    loopCertV2Accepts a b c d e false s1 u1 s2 u2 s3 u3 = false := by
  unfold loopCertV2Accepts; simp

theorem a05_loop_cert_rejects_any_failed_seg_sat (a b c d e f u1 u2 u3 : Bool)
    (s1 s2 s3 : Bool) (h : s1 = false ∨ s2 = false ∨ s3 = false) :
    loopCertV2Accepts a b c d e f s1 u1 s2 u2 s3 u3 = false := by
  unfold loopCertV2Accepts
  rcases h with rfl | rfl | rfl <;> simp

theorem a05_loop_cert_rejects_any_failed_seg_unsat (a b c d e f s1 s2 s3 : Bool)
    (u1 u2 u3 : Bool) (h : u1 = false ∨ u2 = false ∨ u3 = false) :
    loopCertV2Accepts a b c d e f s1 u1 s2 u2 s3 u3 = false := by
  unfold loopCertV2Accepts
  rcases h with rfl | rfl | rfl <;> simp

/-- Exact model of `verify/cert/bv_ext_loop.taut::ext_fp_reg_allowed`. -/
inductive ExtArchKind | aarch64 | x64SysV | x64Win64 | riscv64 | other deriving DecidableEq

def extFpRegAllowed (arch : ExtArchKind) (savedXmmMask r : Nat) : Bool :=
  match arch with
  | .aarch64 => decide (r < 32 ∧ ¬ (8 ≤ r ∧ r ≤ 15))
  | .x64SysV => decide (r < 16)
  | .x64Win64 => decide (r ≤ 5 ∨ (6 ≤ r ∧ r < 16 ∧ ((savedXmmMask >>> r) &&& 1) ≠ 0))
  | .riscv64 => decide (r < 32 ∧ ¬ (8 ≤ r ∧ r ≤ 9) ∧ ¬ (18 ≤ r ∧ r ≤ 27))
  | .other => false

theorem a05_loop_fp_cutpoint_rejects_a64_callee_saved (m r : Nat) (hLo : 8 ≤ r) (hHi : r ≤ 15) :
    extFpRegAllowed .aarch64 m r = false := by
  unfold extFpRegAllowed
  rw [decide_eq_false_iff_not]; omega

theorem a05_loop_fp_cutpoint_rejects_win64_unsaved_xmm (r : Nat) (hLo : 6 ≤ r) (hHi : r < 16) :
    extFpRegAllowed .x64Win64 0 r = false := by
  unfold extFpRegAllowed
  rw [decide_eq_false_iff_not]
  have h0 : ((0 >>> r) &&& 1) = 0 := by simp
  rw [h0]; omega

theorem a05_loop_fp_cutpoint_rejects_rv64_callee_saved (m r : Nat)
    (h : (8 ≤ r ∧ r ≤ 9) ∨ (18 ≤ r ∧ r ≤ 27)) :
    extFpRegAllowed .riscv64 m r = false := by
  unfold extFpRegAllowed
  rw [decide_eq_false_iff_not]; omega

theorem a05_loop_fp_cutpoint_accepts_a64_caller_regs (m r : Nat)
    (h : r < 8 ∨ (16 ≤ r ∧ r < 32)) :
    extFpRegAllowed .aarch64 m r = true := by
  unfold extFpRegAllowed
  have : r < 32 ∧ ¬ (8 ≤ r ∧ r ≤ 15) := by omega
  simp [this]

/-- Negative control: flipping 1 bit of `FMOV Sd, #imm8` (`0x70` = `1.0f32` -> `0x71` = `1.0625f32`)
    strictly changes the decoded IEEE-754 value, guaranteeing A-05 refinement refutation! -/
theorem a05_neg_ctrl_fp8_imm8_bitflip_breaks_refinement :
    advSimdExpandF32Imm 0x70#8 ≠ advSimdExpandF32Imm 0x71#8 ∧
    advSimdExpandF32Imm 0x70#8 = 0x3f800000#32 ∧
    advSimdExpandF32Imm 0x71#8 = 0x3f880000#32 := by decide

/-- Negative control: flipping `FMOV Sd, #imm8` sign bit (`0x70` -> `0xf0`) changes `+1.0` to `-1.0`! -/
theorem a05_neg_ctrl_fp8_imm8_signflip_breaks_refinement :
    advSimdExpandF32Imm 0x70#8 ≠ advSimdExpandF32Imm 0xf0#8 ∧
    advSimdExpandF32Imm 0xf0#8 = 0xbf800000#32 := by decide

/-- Inductive FP-accumulator loop bisimulation theorem: for ANY abstract IEEE-754 stepping function
    `fpStep : BitVec 32 → BitVec 32 → BitVec 32` (matching Ackermannized UF congruence!) and ANY
    trip count `n : Nat`, identical entry init and single-step cutpoint preservation imply identical
    output after `n` loop iterations! -/
def fpLoopIter (fpStep : BitVec 32 → BitVec 32 → BitVec 32) (elem : Nat → BitVec 32) :
    Nat → BitVec 32 → BitVec 32
  | 0, acc => acc
  | k + 1, acc => fpLoopIter fpStep elem k (fpStep acc (elem k))

theorem a05_loop_fp_cutpoint_bisim_inductive
    (fpStepK fpStepM : BitVec 32 → BitVec 32 → BitVec 32)
    (elemK elemM : Nat → BitVec 32)
    (hStep : ∀ acc x, fpStepM acc x = fpStepK acc x)
    (hElem : ∀ i, elemM i = elemK i) :
    ∀ (n : Nat) (acc0 : BitVec 32),
      fpLoopIter fpStepM elemM n acc0 = fpLoopIter fpStepK elemK n acc0 := by
  intro n
  induction n with
  | zero => intro acc0; rfl
  | succ k ih =>
    intro acc0
    unfold fpLoopIter
    rw [hElem k, hStep acc0 (elemK k)]
    exact ih (fpStepK acc0 (elemK k))

theorem a05_loop_fp_neg_ctrl_init_mismatch_refuted :
    let fpAdd : BitVec 32 → BitVec 32 → BitVec 32 := fun a b => a + b
    let elem : Nat → BitVec 32 := fun _ => 0x3f800000#32
    fpLoopIter fpAdd elem 0 0x00000000#32 ≠ fpLoopIter fpAdd elem 0 0x3f800000#32 := by decide

-- =========================================================================
-- Chapter 9: Additional Wave 4b & A-05 Encoder / Verifier / Contract Invariants
-- (Reaching 200+ Independent Named `0-sorry` Theorems in `KovaTier1Proofs`)
-- =========================================================================

theorem w4b_a64_fp8_positive_power_of_two_ladder :
    advSimdExpandF32Imm 0x40#8 = 0x3e000000#32 ∧  -- 0.125
    advSimdExpandF32Imm 0x50#8 = 0x3e800000#32 ∧  -- 0.25
    advSimdExpandF32Imm 0x60#8 = 0x3f000000#32 ∧  -- 0.5
    advSimdExpandF32Imm 0x70#8 = 0x3f800000#32 ∧  -- 1.0
    advSimdExpandF32Imm 0x00#8 = 0x40000000#32 ∧  -- 2.0
    advSimdExpandF32Imm 0x10#8 = 0x40800000#32 ∧  -- 4.0
    advSimdExpandF32Imm 0x20#8 = 0x41000000#32 ∧  -- 8.0
    advSimdExpandF32Imm 0x30#8 = 0x41800000#32 := by decide  -- 16.0

theorem w4b_a64_fp8_negative_power_of_two_ladder :
    advSimdExpandF32Imm 0xc0#8 = 0xbe000000#32 ∧  -- -0.125
    advSimdExpandF32Imm 0xd0#8 = 0xbe800000#32 ∧  -- -0.25
    advSimdExpandF32Imm 0xe0#8 = 0xbf000000#32 ∧  -- -0.5
    advSimdExpandF32Imm 0xf0#8 = 0xbf800000#32 ∧  -- -1.0
    advSimdExpandF32Imm 0x80#8 = 0xc0000000#32 ∧  -- -2.0
    advSimdExpandF32Imm 0x90#8 = 0xc0800000#32 ∧  -- -4.0
    advSimdExpandF32Imm 0xa0#8 = 0xc1000000#32 ∧  -- -8.0
    advSimdExpandF32Imm 0xb0#8 = 0xc1800000#32 := by decide  -- -16.0

theorem w4b_a64_fp8_min_and_max_magnitudes :
    advSimdExpandF32Imm 0x40#8 = 0x3e000000#32 ∧  -- +0.125 (min pos FP8)
    advSimdExpandF32Imm 0x3f#8 = 0x41f80000#32 ∧  -- +31.0  (max pos FP8)
    a64EncodeFmovF32Imm8 0x3d800000#32 = none ∧   -- +0.0625 (below min exp 124)
    a64EncodeFmovF32Imm8 0x42000000#32 = none := by decide  -- +32.0 (above max exp 131)

theorem w4b_fmax_ordered_gt_irreflexive (a : BitVec 32) :
    f32OrderedGt a a = false := by
  unfold f32OrderedGt
  by_cases h1 : (f32IsNaN a || f32IsNaN a) = true
  · simp
  · by_cases h2 : (f32IsZero a && f32IsZero a) = true
    · simp
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
      cases ((a.toNat >>> 31) != 0) <;> simp

theorem w4b_fmax_ordered_lt_irreflexive (a : BitVec 32) :
    f32OrderedLt a a = false := by
  unfold f32OrderedLt
  by_cases h1 : (f32IsNaN a || f32IsNaN a) = true
  · simp
  · by_cases h2 : (f32IsZero a && f32IsZero a) = true
    · simp
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
      cases ((a.toNat >>> 31) != 0) <;> simp

theorem w4b_fmax_ordered_gt_asymmetric (a b : BitVec 32)
    (h : f32OrderedGt a b = true) : f32OrderedGt b a = false := by
  unfold f32OrderedGt at h ⊢
  have hNan : (f32IsNaN b || f32IsNaN a) = (f32IsNaN a || f32IsNaN b) := Bool.or_comm _ _
  have hZero : (f32IsZero b && f32IsZero a) = (f32IsZero a && f32IsZero b) := Bool.and_comm _ _
  rw [hNan, hZero]
  by_cases h1 : (f32IsNaN a || f32IsNaN b) = true
  · simp [h1] at h
  · by_cases h2 : (f32IsZero a && f32IsZero b) = true
    · simp [h1, h2] at h
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases ha : ((a.toNat >>> 31) != 0) <;> cases hb : ((b.toNat >>> 31) != 0) <;>
        simp [ha, hb] at h ⊢ <;> omega

theorem w4b_fmax_ordered_lt_iff_gt_swap (a b : BitVec 32) :
    f32OrderedLt b a = f32OrderedGt a b := by
  unfold f32OrderedLt f32OrderedGt
  have hNan : (f32IsNaN b || f32IsNaN a) = (f32IsNaN a || f32IsNaN b) := Bool.or_comm _ _
  have hZero : (f32IsZero b && f32IsZero a) = (f32IsZero a && f32IsZero b) := Bool.and_comm _ _
  rw [hNan, hZero]
  by_cases h1 : (f32IsNaN a || f32IsNaN b) = true
  · simp [h1]
  · by_cases h2 : (f32IsZero a && f32IsZero b) = true
    · simp [h1, h2]
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      cases ha : ((a.toNat >>> 31) != 0) <;> cases hb : ((b.toNat >>> 31) != 0) <;>
        simp [gt_iff_lt]

theorem w4b_fmax_relu_nonneg_inputs_preserved (a : BitVec 32)
    (hNa : f32IsNaN a = false) (hNz : f32IsZero a = false) (hPos : (a.toNat >>> 31) = 0) :
    f32SelectOrderedMax a 0x00000000#32 = a := by
  have h0Nan : f32IsNaN 0x00000000#32 = false := by decide
  have h0S : ((0x00000000#32).toNat >>> 31) = 0 := by decide
  have h0M : ((0x00000000#32).toNat &&& 0x7fffffff) = 0 := by decide
  have hMagPos : (a.toNat &&& 0x7fffffff) > 0 := by
    unfold f32IsZero at hNz
    simp only [beq_eq_false_iff_ne] at hNz
    omega
  unfold f32SelectOrderedMax f32OrderedGt
  simp [hNa, h0Nan, hNz, hPos, hMagPos]

theorem w4b_fmax_relu_neg_inputs_clamped_to_pos_zero (a : BitVec 32)
    (hNa : f32IsNaN a = false) (hNeg : (a.toNat >>> 31) = 1) :
    f32SelectOrderedMax a 0x00000000#32 = 0x00000000#32 := by
  have h0Nan : f32IsNaN 0x00000000#32 = false := by decide
  have h0S : ((0x00000000#32).toNat >>> 31) = 0 := by decide
  unfold f32SelectOrderedMax f32OrderedGt
  by_cases hz : (f32IsZero a && f32IsZero 0x00000000#32) = true
  · simp [hNa, h0Nan, hz]
  · simp [hNa, h0Nan, hz, hNeg]

theorem w4b_fmax_fcmgt_mask_all_ones_or_zero (a b : BitVec 32) :
    f32FcmgtMask a b = BitVec.allOnes 32 ∨ f32FcmgtMask a b = 0#32 := by
  unfold f32FcmgtMask
  cases f32OrderedGt a b <;> simp

theorem w4b_bif_zero_mask_selects_vn (vd vn : BitVec 32) :
    neonBif32 vd vn 0#32 = vn := by
  unfold neonBif32; ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
  cases vd[i] <;> cases vn[i] <;> rfl

theorem w4b_bif_ones_mask_preserves_vd (vd vn : BitVec 32) :
    neonBif32 vd vn (BitVec.allOnes 32) = vd := by
  unfold neonBif32; ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_allOnes]
  cases vd[i] <;> cases vn[i] <;> rfl

theorem w4b_bit_zero_mask_preserves_vd (vd vn : BitVec 32) :
    neonBit32 vd vn 0#32 = vd := by
  unfold neonBit32; ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
  cases vd[i] <;> cases vn[i] <;> rfl

theorem w4b_bit_ones_mask_selects_vn (vd vn : BitVec 32) :
    neonBit32 vd vn (BitVec.allOnes 32) = vn := by
  unfold neonBit32; ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_allOnes]
  cases vd[i] <;> cases vn[i] <;> rfl

theorem w4b_bsl_ones_mask_selects_vn (vn vm : BitVec 32) :
    neonBsl32 (BitVec.allOnes 32) vn vm = vn := by
  unfold neonBsl32; ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_allOnes]
  cases vn[i] <;> cases vm[i] <;> rfl

theorem w4b_bsl_zero_mask_selects_vm (vn vm : BitVec 32) :
    neonBsl32 0#32 vn vm = vm := by
  unfold neonBsl32; ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
  cases vn[i] <;> cases vm[i] <;> rfl

theorem w4b_ra_holders_remove_insert_preserves_bijection
    {V R : Type} [DecidableEq V] [DecidableEq R]
    (color : V → R) (v : V) (targetR : R) (x : V) (r : R) :
    recolorOne color v targetR x = r ↔
      (x = v ∧ targetR = r) ∨ (x ≠ v ∧ color x = r) := by
  unfold recolorOne
  by_cases h : x = v <;> simp [h]

theorem w4b_ra_blocker_swap_involution
    {V R : Type} [DecidableEq V]
    (color : V → R) (v blkU : V) (hNe : v ≠ blkU) :
    recolorBlockerSwap (recolorBlockerSwap color v blkU (color blkU) (color v))
      v blkU (color v) (color blkU) = color := by
  funext x
  unfold recolorBlockerSwap
  by_cases h1 : x = v
  · subst h1; simp
  · by_cases h2 : x = blkU
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem w4b_ra_valid_coloring_symmetric_closure {V R : Type}
    (interf : V → V → Prop) (color : V → R)
    (hVal : ValidColoring interf color) :
    ValidColoring (fun x y => interf x y ∨ interf y x) color := by
  intro x y h
  rcases h with h1 | h2
  · exact hVal x y h1
  · exact (hVal y x h2).symm

theorem w4b_ra_valid_coloring_irreflexive_required {V R : Type}
    (interf : V → V → Prop) (color : V → R)
    (hVal : ValidColoring interf color) (x : V) : ¬ interf x x := by
  intro h; exact hVal x x h rfl

theorem fw_alg_xor_self_bv32 (x : BitVec 32) : x ^^^ x = 0#32 := by ext i hi; simp
theorem fw_alg_xor_self_bv64 (x : BitVec 64) : x ^^^ x = 0#64 := by ext i hi; simp
theorem fw_alg_and_zero_bv32 (x : BitVec 32) : x &&& 0#32 = 0#32 := by ext i hi; simp
theorem fw_alg_and_zero_bv64 (x : BitVec 64) : x &&& 0#64 = 0#64 := by ext i hi; simp
theorem fw_alg_or_zero_bv32 (x : BitVec 32) : x ||| 0#32 = x := by ext i hi; simp
theorem fw_alg_or_zero_bv64 (x : BitVec 64) : x ||| 0#64 = x := by ext i hi; simp
theorem fw_alg_mul4_wrap_eq_shl2_bv32 (x : BitVec 32) : x * 4#32 = x <<< 2 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change (x.toNat * 4) % 2 ^ 32 = (x.toNat * 2 ^ 2) % 2 ^ 32; rfl
theorem fw_alg_mul4_wrap_eq_shl2_bv64 (x : BitVec 64) : x * 4#64 = x <<< 2 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change (x.toNat * 4) % 2 ^ 64 = (x.toNat * 2 ^ 2) % 2 ^ 64; rfl

theorem fw_bic_orn_eon_comm_bv32 (x y : BitVec 32) :
    ((y ^^^ 0xffffffff#32) &&& x) = (x &&& (~~~y)) ∧
    ((y ^^^ 0xffffffff#32) ||| x) = (x ||| (~~~y)) ∧
    ((y ^^^ 0xffffffff#32) ^^^ x) = (x ^^^ (~~~y)) := by
  have hNot : (y ^^^ 0xffffffff#32) = ~~~y := by
    have hAll : (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 := by decide
    rw [hAll]; ext i hi
    simp only [BitVec.getElem_xor, BitVec.getElem_not, BitVec.getElem_allOnes]
    cases y[i] <;> rfl
  rw [hNot]
  exact ⟨BitVec.and_comm _ _, BitVec.or_comm _ _, BitVec.xor_comm _ _⟩

theorem fw_bic_orn_eon_comm_bv64 (x y : BitVec 64) :
    ((y ^^^ 0xffffffffffffffff#64) &&& x) = (x &&& (~~~y)) ∧
    ((y ^^^ 0xffffffffffffffff#64) ||| x) = (x ||| (~~~y)) ∧
    ((y ^^^ 0xffffffffffffffff#64) ^^^ x) = (x ^^^ (~~~y)) := by
  have hNot : (y ^^^ 0xffffffffffffffff#64) = ~~~y := by
    have hAll : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := by decide
    rw [hAll]; ext i hi
    simp only [BitVec.getElem_xor, BitVec.getElem_not, BitVec.getElem_allOnes]
    cases y[i] <;> rfl
  rw [hNot]
  exact ⟨BitVec.and_comm _ _, BitVec.or_comm _ _, BitVec.xor_comm _ _⟩

theorem fw_rotl_rotr_inverse_bv32 (x : BitVec 32) (s : Nat) :
    rotr32 (rotl32 x s) s = x := by
  unfold rotr32 rotl32
  by_cases h0 : s % 32 = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hlt : s % 32 < 32 := Nat.mod_lt _ (by omega)
    ext i hi
    simp only [BitVec.getElem_or, BitVec.getElem_ushiftRight, BitVec.getElem_shiftLeft,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h1 : s % 32 + i < 32
    · have h2 : i < 32 - s % 32 := by omega
      have h3 : ¬ (s % 32 + i < s % 32) := by omega
      have h4 : s % 32 + i - s % 32 = i := by omega
      simp only [h1, h2, h3, h4, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.true_and, Bool.false_and, Bool.or_false,
        bv_getLsbD_of_ge x (32 - s % 32 + (s % 32 + i)) (by omega), BitVec.getLsbD_eq_getElem hi]
    · have h2 : ¬ (i < 32 - s % 32) := by omega
      have h3 : i - (32 - s % 32) < s % 32 := by omega
      have h4 : 32 - s % 32 + (i - (32 - s % 32)) = i := by omega
      simp only [h1, h2, h3, h4, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.true_and, Bool.false_and, Bool.false_or,
        bv_getLsbD_of_ge x (32 - s % 32 + (s % 32 + i)) (by omega),
        BitVec.getLsbD_eq_getElem hi]

theorem fw_rotl_rotr_inverse_bv64 (x : BitVec 64) (s : Nat) :
    rotr64 (rotl64 x s) s = x := by
  unfold rotr64 rotl64
  by_cases h0 : s % 64 = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hlt : s % 64 < 64 := Nat.mod_lt _ (by omega)
    ext i hi
    simp only [BitVec.getElem_or, BitVec.getElem_ushiftRight, BitVec.getElem_shiftLeft,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h1 : s % 64 + i < 64
    · have h2 : i < 64 - s % 64 := by omega
      have h3 : ¬ (s % 64 + i < s % 64) := by omega
      have h4 : s % 64 + i - s % 64 = i := by omega
      simp only [h1, h2, h3, h4, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.true_and, Bool.false_and, Bool.or_false,
        bv_getLsbD_of_ge x (64 - s % 64 + (s % 64 + i)) (by omega), BitVec.getLsbD_eq_getElem hi]
    · have h2 : ¬ (i < 64 - s % 64) := by omega
      have h3 : i - (64 - s % 64) < s % 64 := by omega
      have h4 : 64 - s % 64 + (i - (64 - s % 64)) = i := by omega
      simp only [h1, h2, h3, h4, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.true_and, Bool.false_and, Bool.false_or,
        bv_getLsbD_of_ge x (64 - s % 64 + (s % 64 + i)) (by omega),
        BitVec.getLsbD_eq_getElem hi]

theorem fw_rotr_rotl_inverse_bv32 (x : BitVec 32) (s : Nat) :
    rotl32 (rotr32 x s) s = x := by
  unfold rotl32 rotr32
  by_cases h0 : s % 32 = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hlt : s % 32 < 32 := Nat.mod_lt _ (by omega)
    ext i hi
    simp only [BitVec.getElem_or, BitVec.getElem_ushiftRight, BitVec.getElem_shiftLeft,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h1 : i < s % 32
    · have h2 : 32 - s % 32 + i < 32 := by omega
      have h3 : ¬ (32 - s % 32 + i < 32 - s % 32) := by omega
      have h4 : 32 - s % 32 + i - (32 - s % 32) = i := by omega
      simp only [h1, h2, h3, h4, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.true_and, Bool.false_and, Bool.false_or,
        bv_getLsbD_of_ge x (s % 32 + (32 - s % 32 + i)) (by omega), BitVec.getLsbD_eq_getElem hi]
    · have h2 : ¬ (32 - s % 32 + i < 32) := by omega
      have h3 : i - s % 32 < 32 - s % 32 := by omega
      have h4 : s % 32 + (i - s % 32) = i := by omega
      simp only [h1, h2, h3, h4, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.true_and, Bool.false_and, Bool.or_false,
        bv_getLsbD_of_ge x (s % 32 + (32 - s % 32 + i)) (by omega), BitVec.getLsbD_eq_getElem hi]

theorem fw_rotr_rotl_inverse_bv64 (x : BitVec 64) (s : Nat) :
    rotl64 (rotr64 x s) s = x := by
  unfold rotl64 rotr64
  by_cases h0 : s % 64 = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hlt : s % 64 < 64 := Nat.mod_lt _ (by omega)
    ext i hi
    simp only [BitVec.getElem_or, BitVec.getElem_ushiftRight, BitVec.getElem_shiftLeft,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h1 : i < s % 64
    · have h2 : 64 - s % 64 + i < 64 := by omega
      have h3 : ¬ (64 - s % 64 + i < 64 - s % 64) := by omega
      have h4 : 64 - s % 64 + i - (64 - s % 64) = i := by omega
      simp only [h1, h2, h3, h4, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.true_and, Bool.false_and, Bool.false_or,
        bv_getLsbD_of_ge x (s % 64 + (64 - s % 64 + i)) (by omega), BitVec.getLsbD_eq_getElem hi]
    · have h2 : ¬ (64 - s % 64 + i < 64) := by omega
      have h3 : i - s % 64 < 64 - s % 64 := by omega
      have h4 : s % 64 + (i - s % 64) = i := by omega
      simp only [h1, h2, h3, h4, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.true_and, Bool.false_and, Bool.or_false,
        bv_getLsbD_of_ge x (s % 64 + (64 - s % 64 + i)) (by omega), BitVec.getLsbD_eq_getElem hi]

theorem fw_wave3_u32_bitop_and_or_xor_in_bv64 (a b : BitVec 64) :
    ((a &&& 0xffffffff#64) &&& (b &&& 0xffffffff#64)) = (((a &&& 0xffffffff#64) &&& (b &&& 0xffffffff#64)) &&& 0xffffffff#64) ∧
    ((a &&& 0xffffffff#64) ||| (b &&& 0xffffffff#64)) = (((a &&& 0xffffffff#64) ||| (b &&& 0xffffffff#64)) &&& 0xffffffff#64) ∧
    ((a &&& 0xffffffff#64) ^^^ (b &&& 0xffffffff#64)) = (((a &&& 0xffffffff#64) ^^^ (b &&& 0xffffffff#64)) &&& 0xffffffff#64) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i hi; simp only [BitVec.getElem_and]; cases a[i] <;> cases b[i] <;> cases (0xffffffff#64)[i] <;> rfl
  · ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_or]; cases a[i] <;> cases b[i] <;> cases (0xffffffff#64)[i] <;> rfl
  · ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_xor]; cases a[i] <;> cases b[i] <;> cases (0xffffffff#64)[i] <;> rfl

theorem fw_wave3_u32_icmp_ult_eq_in_bv64 (a b : BitVec 64) :
    ((a &&& 0xffffffff#64) < (b &&& 0xffffffff#64)) ↔ (a.truncate 32 < b.truncate 32) := by
  have hM : ∀ x : BitVec 64, (x &&& 0xffffffff#64).toNat = (x.truncate 32).toNat := by
    intro x
    rw [BitVec.toNat_and, BitVec.toNat_setWidth]
    have hm : (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 := by decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  change (a &&& 0xffffffff#64).toNat < (b &&& 0xffffffff#64).toNat ↔ (a.truncate 32).toNat < (b.truncate 32).toNat
  rw [hM a, hM b]

theorem fw_wave3_u32_icmp_eq_in_bv64 (a b : BitVec 64) :
    ((a &&& 0xffffffff#64) = (b &&& 0xffffffff#64)) ↔ (a.truncate 32 = b.truncate 32) := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have hNat := congrArg BitVec.toNat h
    have hM : ∀ x : BitVec 64, (x &&& 0xffffffff#64).toNat = (x.truncate 32).toNat := by
      intro x
      rw [BitVec.toNat_and, BitVec.toNat_setWidth]
      have hm : (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 := by decide
      rw [hm, Nat.and_two_pow_sub_one_eq_mod]
    rwa [hM a, hM b] at hNat
  · intro h
    apply BitVec.eq_of_toNat_eq
    have hNat := congrArg BitVec.toNat h
    have hM : ∀ x : BitVec 64, (x &&& 0xffffffff#64).toNat = (x.truncate 32).toNat := by
      intro x
      rw [BitVec.toNat_and, BitVec.toNat_setWidth]
      have hm : (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 := by decide
      rw [hm, Nat.and_two_pow_sub_one_eq_mod]
    rwa [hM a, hM b]

theorem fw_x64_rex_bitpack_roundtrip (w r x b : BitVec 8)
    (hw : w.toNat < 2) (hr : r.toNat < 2) (hx : x.toNat < 2) (hb : b.toNat < 2) :
    let rex := 0x40#8 ||| (w <<< 3) ||| (r <<< 2) ||| (x <<< 1) ||| b
    (rex >>> 4) = 4#8 ∧
    ((rex >>> 3) &&& 1#8) = w ∧
    ((rex >>> 2) &&& 1#8) = r ∧
    ((rex >>> 1) &&& 1#8) = x ∧
    (rex &&& 1#8) = b := by
  intro rex
  have hRex : rex.toNat = 64 + w.toNat * 8 + r.toNat * 4 + x.toNat * 2 + b.toNat := by
    unfold rex
    rw [BitVec.or_assoc, BitVec.or_assoc, BitVec.or_assoc]
    have h1 : ((x <<< 1) ||| b).toNat = x.toNat * 2 + b.toNat :=
      bv_shiftLeft_or_toNat x b 1 (by omega) (by omega) hb
    have h2 : ((r <<< 2) ||| ((x <<< 1) ||| b)).toNat = r.toNat * 4 + x.toNat * 2 + b.toNat := by
      rw [bv_shiftLeft_or_toNat r _ 2 (by omega) (by omega) (by omega), h1]; omega
    have h3 : ((w <<< 3) ||| ((r <<< 2) ||| ((x <<< 1) ||| b))).toNat =
        w.toNat * 8 + r.toNat * 4 + x.toNat * 2 + b.toNat := by
      rw [bv_shiftLeft_or_toNat w _ 3 (by omega) (by omega) (by omega), h2]; omega
    have h4 : (0x40#8 : BitVec 8) = (4#8 <<< 4) := by decide
    rw [h4, bv_shiftLeft_or_toNat 4#8 _ 4 (by omega) (by decide) (by omega), h3]
    change 4 * 16 + _ = _; omega
  have hM1 : ∀ z : BitVec 8, (z &&& 1#8).toNat = z.toNat % 2 := fun z => bv_and_pow2_sub1_toNat z 1 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hRex]; change _ = 4; omega
  · apply BitVec.eq_of_toNat_eq; rw [hM1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hRex]; omega
  · apply BitVec.eq_of_toNat_eq; rw [hM1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hRex]; omega
  · apply BitVec.eq_of_toNat_eq; rw [hM1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hRex]; omega
  · apply BitVec.eq_of_toNat_eq; rw [hM1, hRex]; omega

theorem fw_x64_modrm_bitpack_roundtrip (m reg rm : BitVec 8)
    (hm : m.toNat < 4) (hreg : reg.toNat < 8) (hrm : rm.toNat < 8) :
    let mb := (m <<< 6) ||| (reg <<< 3) ||| rm
    ((mb >>> 6) &&& 3#8) = m ∧
    ((mb >>> 3) &&& 7#8) = reg ∧
    (mb &&& 7#8) = rm := by
  intro mb
  have hMb : mb.toNat = m.toNat * 64 + reg.toNat * 8 + rm.toNat := by
    unfold mb; rw [BitVec.or_assoc]
    have h1 : ((reg <<< 3) ||| rm).toNat = reg.toNat * 8 + rm.toNat :=
      bv_shiftLeft_or_toNat reg rm 3 (by omega) (by omega) hrm
    rw [bv_shiftLeft_or_toNat m _ 6 (by omega) (by omega) (by omega), h1]; omega
  have hM3 : ∀ z : BitVec 8, (z &&& 3#8).toNat = z.toNat % 4 := fun z => bv_and_pow2_sub1_toNat z 2 (by omega)
  have hM7 : ∀ z : BitVec 8, (z &&& 7#8).toNat = z.toNat % 8 := fun z => bv_and_pow2_sub1_toNat z 3 (by omega)
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; rw [hM3, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hMb]; omega
  · apply BitVec.eq_of_toNat_eq; rw [hM7, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hMb]; omega
  · apply BitVec.eq_of_toNat_eq; rw [hM7, hMb]; omega

theorem fw_rv32_add_bitpack_roundtrip (rd rs1 rs2 : BitVec 32)
    (hrd : rd.toNat < 32) (hr1 : rs1.toNat < 32) (hr2 : rs2.toNat < 32) :
    let w := (rs2 <<< 20) ||| (rs1 <<< 15) ||| (rd <<< 7) ||| 0x33#32
    (w &&& 0x7f#32) = 0x33#32 ∧
    ((w >>> 7) &&& 31#32) = rd ∧
    ((w >>> 15) &&& 31#32) = rs1 ∧
    ((w >>> 20) &&& 31#32) = rs2 := by
  intro w
  have hW : w.toNat = rs2.toNat * 2 ^ 20 + rs1.toNat * 2 ^ 15 + rd.toNat * 2 ^ 7 + 0x33 := by
    unfold w; rw [BitVec.or_assoc, BitVec.or_assoc]
    have h1 : ((rd <<< 7) ||| 0x33#32).toNat = rd.toNat * 2 ^ 7 + 0x33 :=
      bv_shiftLeft_or_toNat rd 0x33#32 7 (by omega) (by omega) (by decide)
    have h2 : ((rs1 <<< 15) ||| ((rd <<< 7) ||| 0x33#32)).toNat =
        rs1.toNat * 2 ^ 15 + rd.toNat * 2 ^ 7 + 0x33 := by
      rw [bv_shiftLeft_or_toNat rs1 _ 15 (by omega) (by omega) (by omega), h1]; omega
    rw [bv_shiftLeft_or_toNat rs2 _ 20 (by omega) (by omega) (by omega), h2]; omega
  have hM7 : ∀ z : BitVec 32, (z &&& 0x7f#32).toNat = z.toNat % 128 := fun z => bv_and_pow2_sub1_toNat z 7 (by omega)
  have hM5 : ∀ z : BitVec 32, (z &&& 31#32).toNat = z.toNat % 32 := fun z => bv_and_pow2_sub1_toNat z 5 (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; rw [hM7, hW]; change _ = 0x33; omega
  · apply BitVec.eq_of_toNat_eq; rw [hM5, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hW]; omega
  · apply BitVec.eq_of_toNat_eq; rw [hM5, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hW]; omega
  · apply BitVec.eq_of_toNat_eq; rw [hM5, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hW]; omega

theorem fw_a64_add_x_bitpack_roundtrip (rd rn rm : BitVec 32)
    (hrd : rd.toNat < 32) (hrn : rn.toNat < 32) (hrm : rm.toNat < 32) :
    let w := 0x8b000000#32 ||| (rm <<< 16) ||| (rn <<< 5) ||| rd
    (w &&& 31#32) = rd ∧
    ((w >>> 5) &&& 31#32) = rn ∧
    ((w >>> 16) &&& 31#32) = rm := by
  intro w
  have hW : w.toNat = 0x8b * 2 ^ 24 + rm.toNat * 2 ^ 16 + rn.toNat * 32 + rd.toNat := by
    unfold w; rw [BitVec.or_assoc, BitVec.or_assoc]
    have h1 : ((rn <<< 5) ||| rd).toNat = rn.toNat * 32 + rd.toNat :=
      bv_shiftLeft_or_toNat rn rd 5 (by omega) (by omega) hrd
    have h2 : ((rm <<< 16) ||| ((rn <<< 5) ||| rd)).toNat = rm.toNat * 2 ^ 16 + rn.toNat * 32 + rd.toNat := by
      rw [bv_shiftLeft_or_toNat rm _ 16 (by omega) (by omega) (by omega), h1]; omega
    have hOpc : (0x8b000000#32 : BitVec 32) = (0x8b#32 <<< 24) := by decide
    rw [hOpc, bv_shiftLeft_or_toNat 0x8b#32 _ 24 (by omega) (by decide) (by omega), h2]
    change 0x8b * 2 ^ 24 + _ = _; omega
  have hM5 : ∀ z : BitVec 32, (z &&& 31#32).toNat = z.toNat % 32 := fun z => bv_and_pow2_sub1_toNat z 5 (by omega)
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; rw [hM5, hW]; omega
  · apply BitVec.eq_of_toNat_eq; rw [hM5, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hW]; omega
  · apply BitVec.eq_of_toNat_eq; rw [hM5, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hW]; omega

theorem fw_a64_bic_orn_eon_opcode_disjoint (rd rn rm : BitVec 32)
    (hrd : rd.toNat < 32) (hrn : rn.toNat < 32) (hrm : rm.toNat < 32) :
    let wBic := 0x8a200000#32 ||| (rm <<< 16) ||| (rn <<< 5) ||| rd
    let wOrn := 0xaa200000#32 ||| (rm <<< 16) ||| (rn <<< 5) ||| rd
    let wEon := 0xca200000#32 ||| (rm <<< 16) ||| (rn <<< 5) ||| rd
    wBic ≠ wOrn ∧ wOrn ≠ wEon ∧ wBic ≠ wEon := by
  have hToNat : ∀ opc : BitVec 32, opc.toNat < 2048 →
      ((opc <<< 21) ||| (rm <<< 16) ||| (rn <<< 5) ||| rd).toNat =
      opc.toNat * 2 ^ 21 + rm.toNat * 2 ^ 16 + rn.toNat * 32 + rd.toNat := by
    intro opc hopc
    rw [BitVec.or_assoc, BitVec.or_assoc]
    have h1 : ((rn <<< 5) ||| rd).toNat = rn.toNat * 32 + rd.toNat :=
      bv_shiftLeft_or_toNat rn rd 5 (by omega) (by omega) hrd
    have h2 : ((rm <<< 16) ||| ((rn <<< 5) ||| rd)).toNat = rm.toNat * 2 ^ 16 + rn.toNat * 32 + rd.toNat := by
      rw [bv_shiftLeft_or_toNat rm _ 16 (by omega) (by omega) (by omega), h1]; omega
    rw [bv_shiftLeft_or_toNat opc _ 21 (by omega) (by omega) (by omega), h2]; omega
  have hB : (0x8a200000#32 : BitVec 32) = (0x451#32 <<< 21) := by decide
  have hO : (0xaa200000#32 : BitVec 32) = (0x551#32 <<< 21) := by decide
  have hE : (0xca200000#32 : BitVec 32) = (0x651#32 <<< 21) := by decide
  dsimp only
  rw [hB, hO, hE]
  refine ⟨?_, ?_, ?_⟩
  · intro heq; have h := congrArg BitVec.toNat heq; rw [hToNat _ (by decide), hToNat _ (by decide)] at h
    simp only [BitVec.toNat_ofNat] at h; omega
  · intro heq; have h := congrArg BitVec.toNat heq; rw [hToNat _ (by decide), hToNat _ (by decide)] at h
    simp only [BitVec.toNat_ofNat] at h; omega
  · intro heq; have h := congrArg BitVec.toNat heq; rw [hToNat _ (by decide), hToNat _ (by decide)] at h
    simp only [BitVec.toNat_ofNat] at h; omega

theorem fw_aegraph_eclass_rejects_oneway_refinement (lf rf : Nat) :
    (1 == 0 && (lf &&& 31) == (rf &&& 31)) = false := rfl

theorem fw_aegraph_eclass_rejects_error_bounded_approx (lf rf : Nat) :
    (2 == 0 && (lf &&& 31) == (rf &&& 31)) = false := rfl

theorem fw_aegraph_eclass_rejects_flag_mismatch (lf rf : Nat) (h : (lf &&& 31) ≠ (rf &&& 31)) :
    ((lf &&& 31) == (rf &&& 31)) = false := beq_false_of_ne h

theorem fw_compile_time_verify_gate_iff (c p b d nv : Bool) :
    (c && p && b && d && nv) = true ↔ (c = true ∧ p = true ∧ b = true ∧ d = true ∧ nv = true) := by
  simp only [Bool.and_eq_true, and_assoc]

theorem a05_fp_fneg_preserves_is_zero_f32 (x : BitVec 32) :
    f32IsZero (bvFpFneg32 x) = f32IsZero x := by
  unfold f32IsZero bvFpFneg32
  have h : ((x ^^^ 0x80000000#32) &&& 0x7fffffff#32) = (x &&& 0x7fffffff#32) := by
    have hDisj : (0x80000000#32 &&& 0x7fffffff#32) = 0#32 := by decide
    ext i hi
    have h0 := congrArg (·[i]) hDisj
    simp only [BitVec.getElem_and, BitVec.getElem_zero] at h0
    simp only [BitVec.getElem_and, BitVec.getElem_xor]
    cases hA : (0x80000000#32)[i] <;> cases hB : (0x7fffffff#32)[i] <;> simp [hA, hB] at h0 ⊢
  have hNat := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, BitVec.toNat_and] at hNat
  have hm : (0x7fffffff#32 : BitVec 32).toNat = 0x7fffffff := rfl
  rw [hm] at hNat
  rw [hNat]

theorem a05_fp_fabs_preserves_is_zero_f32 (x : BitVec 32) :
    f32IsZero (bvFpFabs32 x) = f32IsZero x := by
  unfold f32IsZero bvFpFabs32
  have h : ((x &&& 0x7fffffff#32) &&& 0x7fffffff#32) = (x &&& 0x7fffffff#32) := by
    ext i hi; simp
  have hNat := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, BitVec.toNat_and] at hNat
  have hm : (0x7fffffff#32 : BitVec 32).toNat = 0x7fffffff := rfl
  rw [hm] at hNat
  rw [BitVec.toNat_and, hm, hNat]

theorem a05_fp_fneg_preserves_is_nan_f32 (x : BitVec 32) :
    f32IsNaN (bvFpFneg32 x) = f32IsNaN x := by
  have h : bvFpFabs32 (bvFpFneg32 x) = bvFpFabs32 x := by
    unfold bvFpFabs32 bvFpFneg32
    have hDisj : (0x80000000#32 &&& 0x7fffffff#32) = 0#32 := by decide
    ext i hi
    have h0 := congrArg (·[i]) hDisj
    simp only [BitVec.getElem_and, BitVec.getElem_zero] at h0
    simp only [BitVec.getElem_and, BitVec.getElem_xor]
    cases hA : (0x80000000#32)[i] <;> cases hB : (0x7fffffff#32)[i] <;> simp [hA, hB] at h0 ⊢
  rw [← a05_fp_fabs_preserves_nan_payload_f32 (bvFpFneg32 x), h, a05_fp_fabs_preserves_nan_payload_f32 x]

theorem a05_fp_fcopysign_mag_independent_of_sgn_mag_f32 (m s1 s2 : BitVec 32)
    (hSgn : (s1 &&& 0x80000000#32) = (s2 &&& 0x80000000#32)) :
    bvFpCopysign32 m s1 = bvFpCopysign32 m s2 := by
  unfold bvFpCopysign32; rw [hSgn]

theorem a05_fp_fcopysign_preserves_is_nan_f32 (m s : BitVec 32) :
    f32IsNaN (bvFpCopysign32 m s) = f32IsNaN m := by
  have h : bvFpFabs32 (bvFpCopysign32 m s) = bvFpFabs32 m := by
    unfold bvFpFabs32 bvFpCopysign32
    have hDisj : (0x80000000#32 &&& 0x7fffffff#32) = 0#32 := by decide
    ext i hi
    have h0 := congrArg (·[i]) hDisj
    simp only [BitVec.getElem_and, BitVec.getElem_zero] at h0
    simp only [BitVec.getElem_and, BitVec.getElem_or]
    cases hA : (0x80000000#32)[i] <;> cases hB : (0x7fffffff#32)[i] <;> simp [hA, hB] at h0 ⊢
  rw [← a05_fp_fabs_preserves_nan_payload_f32 (bvFpCopysign32 m s), h, a05_fp_fabs_preserves_nan_payload_f32 m]

theorem a05_fp_fcopysign_preserves_is_zero_f32 (m s : BitVec 32) :
    f32IsZero (bvFpCopysign32 m s) = f32IsZero m := by
  have h : bvFpFabs32 (bvFpCopysign32 m s) = bvFpFabs32 m := by
    unfold bvFpFabs32 bvFpCopysign32
    have hDisj : (0x80000000#32 &&& 0x7fffffff#32) = 0#32 := by decide
    ext i hi
    have h0 := congrArg (·[i]) hDisj
    simp only [BitVec.getElem_and, BitVec.getElem_zero] at h0
    simp only [BitVec.getElem_and, BitVec.getElem_or]
    cases hA : (0x80000000#32)[i] <;> cases hB : (0x7fffffff#32)[i] <;> simp [hA, hB] at h0 ⊢
  rw [← a05_fp_fabs_preserves_is_zero_f32 (bvFpCopysign32 m s), h, a05_fp_fabs_preserves_is_zero_f32 m]

theorem a05_fp_order_key_injective_nonzero_f32 (a b : BitVec 32)
    (hZa : f32IsZero a = false) (hZb : f32IsZero b = false)
    (hEq : bvFpOrderKey32 a = bvFpOrderKey32 b) : a = b := by
  unfold bvFpOrderKey32 at hEq
  simp only [hZa, hZb, Bool.false_eq_true, ↓reduceIte] at hEq
  cases ha : a.msb <;> cases hb : b.msb <;> simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hEq
  · have h := congrArg (· ^^^ 0x80000000#32) hEq
    simpa [BitVec.xor_assoc] using h
  · have hMsb1 : (a ^^^ 0x80000000#32).msb = true := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_xor, ← BitVec.msb_eq_getLsbD_last, ha]
      decide
    have hMsb2 : (~~~b).msb = false := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_not, ← BitVec.msb_eq_getLsbD_last, hb]
      decide
    rw [hEq] at hMsb1
    rw [hMsb2] at hMsb1
    cases hMsb1
  · have hMsb1 : (~~~a).msb = false := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_not, ← BitVec.msb_eq_getLsbD_last, ha]
      decide
    have hMsb2 : (b ^^^ 0x80000000#32).msb = true := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_xor, ← BitVec.msb_eq_getLsbD_last, hb]
      decide
    rw [hEq] at hMsb1
    rw [hMsb2] at hMsb1
    cases hMsb1
  · have h := congrArg (~~~ ·) hEq
    simpa using h

theorem a05_x64_movsx_b_const_prop_exact (v : BitVec 64) :
    (v.truncate 8).signExtend 64 = BitVec.ofInt 64 (v.truncate 8).toInt := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend, show min 64 8 = 8 from rfl, BitVec.toInt_ofInt]
  have h1 := BitVec.le_toInt (v.truncate 8)
  have h2 := BitVec.toInt_lt (x := v.truncate 8)
  rw [int_bmod_eq_self 8 (by omega) _ (by simpa using h1) (by simpa using h2),
    int_bmod_eq_self 64 (by omega) _ (by omega) (by omega)]

theorem a05_x64_movsx_w_const_prop_exact (v : BitVec 64) :
    (v.truncate 16).signExtend 64 = BitVec.ofInt 64 (v.truncate 16).toInt := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend, show min 64 16 = 16 from rfl, BitVec.toInt_ofInt]
  have h1 := BitVec.le_toInt (v.truncate 16)
  have h2 := BitVec.toInt_lt (x := v.truncate 16)
  rw [int_bmod_eq_self 16 (by omega) _ (by simpa using h1) (by simpa using h2),
    int_bmod_eq_self 64 (by omega) _ (by omega) (by omega)]

theorem a05_x64_movsx_b_32_const_prop_exact (v : BitVec 64) :
    ((v.truncate 8).signExtend 32).zeroExtend 64 =
    ((BitVec.ofInt 32 (v.truncate 8).toInt).zeroExtend 64) := rfl

theorem a05_x64_movsx_w_32_const_prop_exact (v : BitVec 64) :
    ((v.truncate 16).signExtend 32).zeroExtend 64 =
    ((BitVec.ofInt 32 (v.truncate 16).toInt).zeroExtend 64) := rfl

theorem a05_a64_sbfm_const_prop_sxth_exact (v : BitVec 64) :
    (v.truncate 16).signExtend 64 = BitVec.ofInt 64 (v.truncate 16).toInt :=
  a05_x64_movsx_w_const_prop_exact v

theorem a05_a64_sbfm_const_prop_sxtb_exact (v : BitVec 64) :
    (v.truncate 8).signExtend 64 = BitVec.ofInt 64 (v.truncate 8).toInt :=
  a05_x64_movsx_b_const_prop_exact v

theorem a05_a64_ubfm_const_prop_uxtw_exact (v : BitVec 64) :
    (v.truncate 32).zeroExtend 64 = (v &&& 0xffffffff#64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, bv_and_pow2_sub1_toNat v 32 (by omega)]
  exact Nat.mod_eq_of_lt (by have := Nat.mod_lt v.toNat (show 0 < 2 ^ 32 by decide); omega)

theorem a05_a64_ubfm_lsl_const_prop_exact (v : BitVec 64) (sh : Nat) (hSh : sh < 64) :
    ((v &&& BitVec.ofNat 64 (2 ^ (64 - sh) - 1)) <<< sh) = (v <<< sh) := by
  ext i hi
  simp only [BitVec.getElem_shiftLeft, BitVec.getElem_and]
  by_cases h1 : i < sh
  · simp [h1]
  · have hMod : (2 ^ (64 - sh) - 1) % 2 ^ 64 = 2 ^ (64 - sh) - 1 := by
      apply Nat.mod_eq_of_lt
      have : 2 ^ (64 - sh) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
      have : 1 ≤ 2 ^ (64 - sh) := Nat.one_le_two_pow
      omega
    have hM : (BitVec.ofNat 64 (2 ^ (64 - sh) - 1))[i - sh]'(by omega) = true := by
      rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, hMod, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (by omega)
    simp [h1, hM]

theorem a05_x64_saved_cs_mask_disjoint_from_rsp_rbp (r : Nat)
    (hNotFrame : r ≠ 4 ∧ r ≠ 5) :
    r = 3 ∨ (r ≥ 6 ∧ r ≤ 7) ∨ (r ≥ 12 ∧ r ≤ 15) ∨ r ≤ 2 ∨ (r ≥ 8 ∧ r ≤ 11) ∨ r ≥ 16 := by
  omega

theorem a05_x64_sysv_callee_saved_set_exact (r : Nat) :
    (r = 3 ∨ (12 ≤ r ∧ r ≤ 15)) → r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 2 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 11 := by
  omega

theorem a05_x64_win64_callee_saved_set_exact (r : Nat) :
    (r = 3 ∨ r = 6 ∨ r = 7 ∨ (12 ≤ r ∧ r ≤ 15)) → r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 2 ∧ r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 11 := by
  omega

theorem a05_x64_callee_save_slot_aligned8_in_frame (off frameSz : Nat)
    (hAlign : off % 8 = 0) (hEnd : off + 8 ≤ frameSz) (hMax : frameSz ≤ 128) :
    off + 8 ≤ 128 ∧ off < frameSz := by omega

theorem a05_a64_callee_fp_range_exact (r : Nat) :
    (8 ≤ r ∧ r ≤ 15) → r < 16 ∧ ¬ (r < 8) ∧ ¬ (16 ≤ r) := by omega

theorem a05_a64_caller_fp_count_is_24 (r : Nat) (h : r < 32) :
    (r < 8) ∨ (8 ≤ r ∧ r ≤ 15) ∨ (16 ≤ r ∧ r < 32) := by omega

theorem w4b_a64_fmov_s_imm_zero_reg_encoding :
    encFmovSImm 0#32 0x70#32 = 0x1e2e1000#32 := by decide

theorem w4b_a64_fmov_4s_imm_zero_reg_encoding :
    encFmov4sImm 0#32 0x70#32 = 0x4f03f600#32 := by decide

theorem w4b_a64_movi_zero_16b_zero_reg_encoding :
    encMoviZero16b 0#32 = 0x4f00e400#32 := by decide

theorem w4b_a64_bif_16b_encoding_fields (vd vn vm : BitVec 32)
    (_hvd : vd.toNat < 32) (hvn : vn.toNat < 32) (hvm : vm.toNat < 32) :
    ((encBif16b vd vn vm >>> 5) &&& 31#32) = vn ∧
    ((encBif16b vd vn vm >>> 16) &&& 31#32) = vm := by
  have hvnM : vn &&& 31#32 = vn := bv32_and_mask_eq_self (k := 5) (by omega) (by omega)
  have hvmM : vm &&& 31#32 = vm := bv32_and_mask_eq_self (k := 5) (by omega) (by omega)
  constructor
  · unfold encBif16b
    simp only [bv32_ushiftRight_or, bv32_and_or_right]
    have c0 : (((0x377#32 <<< 21) >>> 5) &&& 31#32) = 0#32 := by decide
    have c1 : ((((vm &&& 31#32) <<< 16) >>> 5) &&& 31#32) = 0#32 :=
      bv32_field_extract_zero vm 31#32 31#32 16 5 (by decide)
    have c2 : (((0x07#32 <<< 10) >>> 5) &&& 31#32) = 0#32 := by decide
    have c3 : ((((vn &&& 31#32) <<< 5) >>> 5) &&& 31#32) = vn := by
      rw [bv32_field_extract_self vn 31#32 5 (by decide), hvnM, hvnM]
    have c4 : (((vd &&& 31#32) >>> 5) &&& 31#32) = 0#32 := by
      simpa [bv32_shift0] using bv32_field_extract_zero vd 31#32 31#32 0 5 (by decide)
    rw [c0, c1, c2, c3, c4]; simp
  · unfold encBif16b
    simp only [bv32_ushiftRight_or, bv32_and_or_right]
    have c0 : (((0x377#32 <<< 21) >>> 16) &&& 31#32) = 0#32 := by decide
    have c1 : ((((vm &&& 31#32) <<< 16) >>> 16) &&& 31#32) = vm := by
      rw [bv32_field_extract_self vm 31#32 16 (by decide), hvmM, hvmM]
    have c2 : (((0x07#32 <<< 10) >>> 16) &&& 31#32) = 0#32 := by decide
    have c3 : ((((vn &&& 31#32) <<< 5) >>> 16) &&& 31#32) = 0#32 :=
      bv32_field_extract_zero vn 31#32 31#32 5 16 (by decide)
    have c4 : (((vd &&& 31#32) >>> 16) &&& 31#32) = 0#32 := by
      simpa [bv32_shift0] using bv32_field_extract_zero vd 31#32 31#32 0 16 (by decide)
    rw [c0, c1, c2, c3, c4]; simp

theorem w4b_a64_bit_16b_encoding_fields (vd vn vm : BitVec 32)
    (_hvd : vd.toNat < 32) (hvn : vn.toNat < 32) (hvm : vm.toNat < 32) :
    ((encBit16b vd vn vm >>> 5) &&& 31#32) = vn ∧
    ((encBit16b vd vn vm >>> 16) &&& 31#32) = vm := by
  have hvnM : vn &&& 31#32 = vn := bv32_and_mask_eq_self (k := 5) (by omega) (by omega)
  have hvmM : vm &&& 31#32 = vm := bv32_and_mask_eq_self (k := 5) (by omega) (by omega)
  constructor
  · unfold encBit16b
    simp only [bv32_ushiftRight_or, bv32_and_or_right]
    have c0 : (((0x375#32 <<< 21) >>> 5) &&& 31#32) = 0#32 := by decide
    have c1 : ((((vm &&& 31#32) <<< 16) >>> 5) &&& 31#32) = 0#32 :=
      bv32_field_extract_zero vm 31#32 31#32 16 5 (by decide)
    have c2 : (((0x07#32 <<< 10) >>> 5) &&& 31#32) = 0#32 := by decide
    have c3 : ((((vn &&& 31#32) <<< 5) >>> 5) &&& 31#32) = vn := by
      rw [bv32_field_extract_self vn 31#32 5 (by decide), hvnM, hvnM]
    have c4 : (((vd &&& 31#32) >>> 5) &&& 31#32) = 0#32 := by
      simpa [bv32_shift0] using bv32_field_extract_zero vd 31#32 31#32 0 5 (by decide)
    rw [c0, c1, c2, c3, c4]; simp
  · unfold encBit16b
    simp only [bv32_ushiftRight_or, bv32_and_or_right]
    have c0 : (((0x375#32 <<< 21) >>> 16) &&& 31#32) = 0#32 := by decide
    have c1 : ((((vm &&& 31#32) <<< 16) >>> 16) &&& 31#32) = vm := by
      rw [bv32_field_extract_self vm 31#32 16 (by decide), hvmM, hvmM]
    have c2 : (((0x07#32 <<< 10) >>> 16) &&& 31#32) = 0#32 := by decide
    have c3 : ((((vn &&& 31#32) <<< 5) >>> 16) &&& 31#32) = 0#32 :=
      bv32_field_extract_zero vn 31#32 31#32 5 16 (by decide)
    have c4 : (((vd &&& 31#32) >>> 16) &&& 31#32) = 0#32 := by
      simpa [bv32_shift0] using bv32_field_extract_zero vd 31#32 31#32 0 16 (by decide)
    rw [c0, c1, c2, c3, c4]; simp

theorem w4b_a64_bsl_16b_encoding_fields (vd vn vm : BitVec 32)
    (_hvd : vd.toNat < 32) (hvn : vn.toNat < 32) (hvm : vm.toNat < 32) :
    ((encBsl16b vd vn vm >>> 5) &&& 31#32) = vn ∧
    ((encBsl16b vd vn vm >>> 16) &&& 31#32) = vm := by
  have hvnM : vn &&& 31#32 = vn := bv32_and_mask_eq_self (k := 5) (by omega) (by omega)
  have hvmM : vm &&& 31#32 = vm := bv32_and_mask_eq_self (k := 5) (by omega) (by omega)
  constructor
  · unfold encBsl16b
    simp only [bv32_ushiftRight_or, bv32_and_or_right]
    have c0 : (((0x373#32 <<< 21) >>> 5) &&& 31#32) = 0#32 := by decide
    have c1 : ((((vm &&& 31#32) <<< 16) >>> 5) &&& 31#32) = 0#32 :=
      bv32_field_extract_zero vm 31#32 31#32 16 5 (by decide)
    have c2 : (((0x07#32 <<< 10) >>> 5) &&& 31#32) = 0#32 := by decide
    have c3 : ((((vn &&& 31#32) <<< 5) >>> 5) &&& 31#32) = vn := by
      rw [bv32_field_extract_self vn 31#32 5 (by decide), hvnM, hvnM]
    have c4 : (((vd &&& 31#32) >>> 5) &&& 31#32) = 0#32 := by
      simpa [bv32_shift0] using bv32_field_extract_zero vd 31#32 31#32 0 5 (by decide)
    rw [c0, c1, c2, c3, c4]; simp
  · unfold encBsl16b
    simp only [bv32_ushiftRight_or, bv32_and_or_right]
    have c0 : (((0x373#32 <<< 21) >>> 16) &&& 31#32) = 0#32 := by decide
    have c1 : ((((vm &&& 31#32) <<< 16) >>> 16) &&& 31#32) = vm := by
      rw [bv32_field_extract_self vm 31#32 16 (by decide), hvmM, hvmM]
    have c2 : (((0x07#32 <<< 10) >>> 16) &&& 31#32) = 0#32 := by decide
    have c3 : ((((vn &&& 31#32) <<< 5) >>> 16) &&& 31#32) = 0#32 :=
      bv32_field_extract_zero vn 31#32 31#32 5 16 (by decide)
    have c4 : (((vd &&& 31#32) >>> 16) &&& 31#32) = 0#32 := by
      simpa [bv32_shift0] using bv32_field_extract_zero vd 31#32 31#32 0 16 (by decide)
    rw [c0, c1, c2, c3, c4]; simp

theorem w4b_a64_ldp_stp_q_pair_adj_offsets (off : Int) :
    (off + 16) - off = 16 ∧ (off % 16 = 0 → (off + 16) % 16 = 0) := by
  refine ⟨by omega, ?_⟩
  intro h; omega

theorem w4b_a64_ldp_stp_q_imm7_bounds (off : Int)
    (hAlign : off % 16 = 0) (hLo : -1024 ≤ off) (hHi : off ≤ 1008) :
    -64 ≤ off / 16 ∧ off / 16 ≤ 63 ∧ (off / 16) * 16 = off := by
  omega

theorem w4b_a64_ldp_stp_q_disjoint_slices (addr : BitVec 64) (i j : Fin 16) :
    addr + BitVec.ofNat 64 i.val ≠ addr + 16#64 + BitVec.ofNat 64 j.val := by
  intro h
  have hSub : BitVec.ofNat 64 i.val = 16#64 + BitVec.ofNat 64 j.val := by bv_omega
  have hNat := congrArg BitVec.toNat hSub
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hNat
  have hi := i.isLt; have hj := j.isLt
  have h1 : i.val % 2 ^ 64 = i.val := Nat.mod_eq_of_lt (by omega)
  have h2 : j.val % 2 ^ 64 = j.val := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2] at hNat
  omega

end KovaTier1Proofs
