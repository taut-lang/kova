/-
  proofs/lean4/LeafMcRefinement.lean — Formal Soundness of x86_64 Leaf DIV/IDIV Width Reductions

  Proves that the zero-extension (`UdivR` with `rdx == 0`) and sign-extension (`SdivR` with
  `rdx == CDQ/CQO(rax)`) fast-paths in `verify/leaf_mc_x64_sym.taut` are bit-exact refinements
  of full architectural 2W-bit by W-bit x86_64 `DIV` / `IDIV` (`W ∈ {32, 64}`), plus concrete
  negative controls showing both guards are strictly necessary.

  Zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace LeafMcRefinement

/-- Architectural x86_64 `CDQ` / `CQO` high-half sign fill: all-ones if MSB is 1, else 0. -/
def x64SignFill {w : Nat} (x : BitVec w) : BitVec w :=
  if x.msb then BitVec.allOnes w else 0#w

/-- Exact equivalence between `CDQ`/`CQO` high-half fill concatenation and `2w`-bit `signExtend`. -/
theorem x64SignFill_append_eq_signExtend (w : Nat) (x : BitVec w) :
    (x64SignFill x ++ x) = BitVec.signExtend (w + w) x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  rw [BitVec.getLsbD_append, BitVec.getLsbD_signExtend]
  by_cases hi : i < w + w
  · simp only [hi, decide_true, Bool.true_and]
    by_cases h : i < w
    · simp [h]
    · simp only [h, ↓reduceIte, x64SignFill]
      have hsub : i - w < w := by omega
      cases hm : x.msb <;> simp [hsub]
  · have hnot : ¬ (i < w) := by omega
    have hnot_sub : ¬ (i - w < w) := by omega
    simp only [hi, hnot, decide_false, Bool.false_and, ↓reduceIte, x64SignFill]
    cases hm : x.msb <;> simp [hnot_sub]

private theorem extractLsb'_toNat_eq (start len n : Nat) (x : BitVec n) :
    (x.extractLsb' start len).toNat = (x.toNat / 2 ^ start) % 2 ^ len := by
  simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

private theorem udiv_zero_hi_toNat (w : Nat) (lo : BitVec w) :
    (0#w ++ lo).toNat = lo.toNat := by
  rw [BitVec.toNat_append]
  simp

private theorem zeroExtend_double_toNat (w : Nat) (dv : BitVec w) :
    (BitVec.zeroExtend (w + w) dv).toNat = dv.toNat := by
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hdv := dv.isLt
  have hpow : 2 ^ w ≤ 2 ^ (w + w) := Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hdv hpow)

/-- Core width-parametric soundness theorem for x86_64 `UdivR` fast-path (`hi = 0#w`):
    When `rdx = 0` and `dv ≠ 0`, 2W-bit unsigned division `(0#w ++ lo) / zeroExtend(dv)`
    (1) NEVER overflows (`high w bits == 0`),
    (2) has low `w` bits of quotient equal to `lo.udiv dv`, and
    (3) has low `w` bits of remainder equal to `lo.umod dv`. -/
theorem x64_udiv_zero_hi_reduces (w : Nat) (lo dv : BitVec w) (_hdv : dv ≠ 0#w) :
    let num : BitVec (w + w) := 0#w ++ lo
    let den : BitVec (w + w) := BitVec.zeroExtend (w + w) dv
    let q2  : BitVec (w + w) := num.udiv den
    let r2  : BitVec (w + w) := num.umod den
    q2.extractLsb' w w = 0#w ∧
    q2.extractLsb' 0 w = lo.udiv dv ∧
    r2.extractLsb' 0 w = lo.umod dv := by
  intro num den q2 r2
  have hnum : num.toNat = lo.toNat := udiv_zero_hi_toNat w lo
  have hden : den.toNat = dv.toNat := zeroExtend_double_toNat w dv
  have hq2 : q2.toNat = lo.toNat / dv.toNat := by
    change (num / den).toNat = lo.toNat / dv.toNat
    rw [BitVec.toNat_udiv, hnum, hden]
  have hr2 : r2.toNat = lo.toNat % dv.toNat := by
    change (num % den).toNat = lo.toNat % dv.toNat
    rw [BitVec.toNat_umod, hnum, hden]
  have hq_lt : q2.toNat < 2 ^ w := by
    rw [hq2]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) lo.isLt
  have hr_lt : r2.toNat < 2 ^ w := by
    rw [hr2]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) lo.isLt
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [extractLsb'_toNat_eq]
    have hdiv0 : q2.toNat / 2 ^ w = 0 := Nat.div_eq_of_lt hq_lt
    simp [hdiv0]
  · apply BitVec.eq_of_toNat_eq
    rw [extractLsb'_toNat_eq]
    change (q2.toNat / 1) % 2 ^ w = (lo / dv).toNat
    rw [BitVec.toNat_udiv, Nat.div_one, Nat.mod_eq_of_lt hq_lt, hq2]
  · apply BitVec.eq_of_toNat_eq
    rw [extractLsb'_toNat_eq]
    change (r2.toNat / 1) % 2 ^ w = (lo % dv).toNat
    rw [BitVec.toNat_umod, Nat.div_one, Nat.mod_eq_of_lt hr_lt, hr2]

/-- Concrete 64-bit (`DIV r64` with `rdx = 0`) and 32-bit (`DIV r32` with `edx = 0`) specializations. -/
theorem x64_udiv64_zero_hi_reduces (lo dv : BitVec 64) (hdv : dv ≠ 0#64) :
    let q2 := (0#64 ++ lo).udiv (BitVec.zeroExtend 128 dv)
    let r2 := (0#64 ++ lo).umod (BitVec.zeroExtend 128 dv)
    q2.extractLsb' 64 64 = 0#64 ∧
    q2.extractLsb' 0 64 = lo.udiv dv ∧
    r2.extractLsb' 0 64 = lo.umod dv :=
  x64_udiv_zero_hi_reduces 64 lo dv hdv

theorem x64_udiv32_zero_hi_reduces (lo dv : BitVec 32) (hdv : dv ≠ 0#32) :
    let q2 := (0#32 ++ lo).udiv (BitVec.zeroExtend 64 dv)
    let r2 := (0#32 ++ lo).umod (BitVec.zeroExtend 64 dv)
    q2.extractLsb' 32 32 = 0#32 ∧
    q2.extractLsb' 0 32 = lo.udiv dv ∧
    r2.extractLsb' 0 32 = lo.umod dv :=
  x64_udiv_zero_hi_reduces 32 lo dv hdv

private theorem pow2_succ_half (w : Nat) (hw : 1 ≤ w) :
    2 ^ w = 2 * 2 ^ (w - 1) := by
  have hw_eq : w = (w - 1) + 1 := by omega
  conv => lhs; rw [hw_eq, Nat.pow_succ, Nat.mul_comm]

private theorem int_pow2_eq_ofNat (k : Nat) :
    (2 ^ k : Int) = ((2 ^ k : Nat) : Int) := by
  simp

private theorem pow2_double_gt (w : Nat) (hw : 2 ≤ w) :
    ((2 ^ (w - 1) : Nat) : Int) < ((2 ^ (w + w - 1) : Nat) : Int) := by
  have hlt : w - 1 < w + w - 1 := by omega
  have hnat : 2 ^ (w - 1) < 2 ^ (w + w - 1) := Nat.pow_lt_pow_right (by omega) hlt
  omega

private theorem tdiv_abs_le_self (a b : Int) :
    a.tdiv b ≤ (a.natAbs : Int) ∧ -(a.natAbs : Int) ≤ a.tdiv b := by
  have h1 : (a.tdiv b).natAbs = a.natAbs / b.natAbs := Int.natAbs_tdiv a b
  have hle : (a.tdiv b).natAbs ≤ a.natAbs := by
    rw [h1]
    exact Nat.div_le_self a.natAbs b.natAbs
  omega

private theorem toInt_intMin_eq (w : Nat) (hw : 1 ≤ w) :
    (BitVec.intMin w).toInt = -((2 ^ (w - 1) : Nat) : Int) := by
  rw [BitVec.toInt_intMin]
  have h2 := pow2_succ_half w hw
  have hlt : 2 ^ (w - 1) < 2 ^ w := by
    have : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
    omega
  rw [Nat.mod_eq_of_lt hlt]

private theorem toInt_negOne_eq (w : Nat) (hw : 1 ≤ w) :
    (-(1#w)).toInt = -1 := by
  have h : -(1#w) = BitVec.allOnes w := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_neg, BitVec.toNat_allOnes]
    have hpow : 2 ≤ 2 ^ w := Nat.le_self_pow (by omega) 2
    have h1 : (1#w).toNat = 1 := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h, BitVec.toInt_allOnes]
  have hpos : 0 < w := by omega
  simp [hpos]

private theorem bmod_eq_self_of_range (w : Nat) (hw : 1 ≤ w) (z : Int)
    (hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ z) (hhi : z < ((2 ^ (w - 1) : Nat) : Int)) :
    z.bmod (2 ^ w) = z := by
  have h2nat := pow2_succ_half w hw
  have hdiv : ((2 ^ w : Nat) + 1) / 2 = 2 ^ (w - 1) := by omega
  have hdiv_int : (((2 ^ w : Nat) : Int) + 1) / 2 = ((2 ^ (w - 1) : Nat) : Int) := by omega
  unfold Int.bmod
  by_cases hz : 0 ≤ z
  · have hmod : z % ((2 ^ w : Nat) : Int) = z := Int.emod_eq_of_lt hz (by omega)
    simp only [hmod, hdiv_int]
    split
    · rfl
    · omega
  · have hmod : z % ((2 ^ w : Nat) : Int) = z + ((2 ^ w : Nat) : Int) := by
      have h1 : (z + ((2 ^ w : Nat) : Int)) % ((2 ^ w : Nat) : Int) = z % ((2 ^ w : Nat) : Int) :=
        Int.add_emod_right z ((2 ^ w : Nat) : Int)
      rw [← h1]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    simp only [hmod, hdiv_int]
    split
    · omega
    · omega

private theorem bmod_eq_self_iff_lt_half (w : Nat) (hw : 1 ≤ w) (z : Int)
    (hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ z) (hhi : z ≤ ((2 ^ (w - 1) : Nat) : Int)) :
    z.bmod (2 ^ w) = z ↔ z < ((2 ^ (w - 1) : Nat) : Int) := by
  have h2nat := pow2_succ_half w hw
  have hdiv_int : (((2 ^ w : Nat) : Int) + 1) / 2 = ((2 ^ (w - 1) : Nat) : Int) := by omega
  have hp_nat : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  constructor
  · intro heq
    by_cases hlt : z < ((2 ^ (w - 1) : Nat) : Int)
    · exact hlt
    · have hz : z = ((2 ^ (w - 1) : Nat) : Int) := by omega
      rw [hz] at heq
      have hb : (((2 ^ (w - 1) : Nat) : Int)).bmod (2 ^ w) = -((2 ^ (w - 1) : Nat) : Int) := by
        unfold Int.bmod
        have hmod : ((2 ^ (w - 1) : Nat) : Int) % ((2 ^ w : Nat) : Int) = ((2 ^ (w - 1) : Nat) : Int) :=
          Int.emod_eq_of_lt (by omega) (by omega)
        simp only [hmod, hdiv_int]
        split <;> omega
      omega
  · exact bmod_eq_self_of_range w hw z hlo

private theorem signExtend_double_toInt (w : Nat) (hw : 1 ≤ w) (x : BitVec w) :
    (BitVec.signExtend (w + w) x).toInt = x.toInt := by
  have hlt := BitVec.toInt_signExtend (w := w) (v := w + w) x
  have hmin : min (w + w) w = w := Nat.min_eq_right (by omega)
  rw [hmin] at hlt
  rw [hlt]
  have hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ x.toInt := by
    have h := BitVec.le_toInt x
    rw [int_pow2_eq_ofNat] at h
    exact h
  have hhi : x.toInt < ((2 ^ (w - 1) : Nat) : Int) := by
    have h : x.toInt < (2 ^ (w - 1) : Int) := BitVec.toInt_lt
    rw [int_pow2_eq_ofNat] at h
    exact h
  exact bmod_eq_self_of_range w hw x.toInt hlo hhi

private theorem toNat_bmod_eq_toInt_bmod (w : Nat) (x : BitVec (w + w)) :
    (x.toNat : Int).bmod (2 ^ w) = x.toInt.bmod (2 ^ w) := by
  have h2pow : ((2 ^ (w + w) : Nat) : Int) = ((2 ^ w : Nat) : Int) * ((2 ^ w : Nat) : Int) := by
    have : 2 ^ (w + w) = 2 ^ w * 2 ^ w := Nat.pow_add 2 w w
    omega
  have hmod : (x.toNat : Int) % ((2 ^ w : Nat) : Int) = x.toInt % ((2 ^ w : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    split
    · rfl
    · rw [h2pow]
      have h1 : ((x.toNat : Int) - ((2 ^ w : Nat) : Int) * ((2 ^ w : Nat) : Int)) % ((2 ^ w : Nat) : Int) =
          (x.toNat : Int) % ((2 ^ w : Nat) : Int) := by
        rw [Int.sub_eq_add_neg, ← Int.neg_mul]
        exact Int.add_mul_emod_self_right _ _ _
      exact h1.symm
  unfold Int.bmod
  simp only [hmod]

private theorem tdiv_eq_half_iff (w : Nat) (hw : 2 ≤ w) (a b : Int)
    (ha_lo : -((2 ^ (w - 1) : Nat) : Int) ≤ a) (ha_hi : a < ((2 ^ (w - 1) : Nat) : Int))
    (hb_ne : b ≠ 0) :
    a.tdiv b = ((2 ^ (w - 1) : Nat) : Int) ↔ (a = -((2 ^ (w - 1) : Nat) : Int) ∧ b = -1) := by
  have hp_nat : 2 ≤ 2 ^ (w - 1) := Nat.le_self_pow (by omega) 2
  constructor
  · intro heq
    have hna : a.natAbs ≤ 2 ^ (w - 1) := by omega
    have hnb : 1 ≤ b.natAbs := by omega
    have hqna : (a.tdiv b).natAbs = 2 ^ (w - 1) := by
      have h := congrArg Int.natAbs heq
      simpa using h
    rw [Int.natAbs_tdiv] at hqna
    change a.natAbs / b.natAbs = 2 ^ (w - 1) at hqna
    have hdiv_le : a.natAbs / b.natAbs ≤ a.natAbs := Nat.div_le_self _ _
    have hna_eq : a.natAbs = 2 ^ (w - 1) := by omega
    have ha_eq : a = -((2 ^ (w - 1) : Nat) : Int) := by omega
    have hnb_eq : b.natAbs = 1 := by
      by_cases h1 : b.natAbs = 1
      · exact h1
      · have hge2 : 2 ≤ b.natAbs := by omega
        have hlt : a.natAbs / b.natAbs < a.natAbs :=
          Nat.div_lt_self (by omega) hge2
        omega
    have hb_cases : b = 1 ∨ b = -1 := by omega
    rcases hb_cases with rfl | rfl
    · rw [ha_eq, Int.tdiv_one] at heq
      omega
    · exact ⟨ha_eq, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rw [Int.tdiv_neg, Int.tdiv_one]
    omega

/-- Core width-parametric soundness theorem for x86_64 `SdivR` fast-path (`hi = CDQ/CQO(lo)`):
    For every `w ≥ 2` (specifically `w = 32` and `w = 64`) and all `lo, dv : BitVec w` with `dv ≠ 0`:
    1. Exact architectural overflow equivalence:
       `signExtend(q2[w-1:0]) ≠ q2  ↔  (lo == intMin w ∧ dv == -(1#w))`
    2. Exact low-`w` quotient equivalence: `q2.extractLsb' 0 w = lo.sdiv dv`
    3. Exact low-`w` remainder equivalence: `r2.extractLsb' 0 w = lo.srem dv`. -/
theorem x64_sdiv_sext_hi_reduces (w : Nat) (hw : 2 ≤ w) (lo dv : BitVec w) (hdv : dv ≠ 0#w) :
    let num : BitVec (w + w) := x64SignFill lo ++ lo
    let den : BitVec (w + w) := BitVec.signExtend (w + w) dv
    let q2  : BitVec (w + w) := num.sdiv den
    let r2  : BitVec (w + w) := num.srem den
    (BitVec.signExtend (w + w) (q2.extractLsb' 0 w) ≠ q2 ↔
      (lo = BitVec.intMin w ∧ dv = -(1#w))) ∧
    q2.extractLsb' 0 w = lo.sdiv dv ∧
    r2.extractLsb' 0 w = lo.srem dv := by
  intro num den q2 r2
  have hw1 : 1 ≤ w := by omega
  have hw2_1 : 1 ≤ w + w := by omega
  have hnum_eq : num = BitVec.signExtend (w + w) lo := x64SignFill_append_eq_signExtend w lo
  have hnum_int : num.toInt = lo.toInt := by
    rw [hnum_eq]
    exact signExtend_double_toInt w hw1 lo
  have hden_int : den.toInt = dv.toInt := signExtend_double_toInt w hw1 dv
  have hdv_ne : dv.toInt ≠ 0 := by
    intro h0
    apply hdv
    apply BitVec.eq_of_toInt_eq
    simpa using h0
  have hlo_ge : -((2 ^ (w - 1) : Nat) : Int) ≤ lo.toInt := by
    have h := BitVec.le_toInt lo; rw [int_pow2_eq_ofNat] at h; exact h
  have hlo_lt : lo.toInt < ((2 ^ (w - 1) : Nat) : Int) := by
    have h : lo.toInt < (2 ^ (w - 1) : Int) := BitVec.toInt_lt; rw [int_pow2_eq_ofNat] at h; exact h
  have hdv_ge : -((2 ^ (w - 1) : Nat) : Int) ≤ dv.toInt := by
    have h := BitVec.le_toInt dv; rw [int_pow2_eq_ofNat] at h; exact h
  have hdv_lt : dv.toInt < ((2 ^ (w - 1) : Nat) : Int) := by
    have h : dv.toInt < (2 ^ (w - 1) : Int) := BitVec.toInt_lt; rw [int_pow2_eq_ofNat] at h; exact h
  have hpow_gt := pow2_double_gt w hw
  have ⟨hq_le, hq_ge⟩ := tdiv_abs_le_self lo.toInt dv.toInt
  have hlo_abs : (lo.toInt.natAbs : Int) ≤ ((2 ^ (w - 1) : Nat) : Int) := by omega
  have hq2_toInt : q2.toInt = lo.toInt.tdiv dv.toInt := by
    show (num.sdiv den).toInt = lo.toInt.tdiv dv.toInt
    rw [BitVec.toInt_sdiv, hnum_int, hden_int]
    exact bmod_eq_self_of_range (w + w) hw2_1 _ (by omega) (by omega)
  have hq_lo_toInt : (q2.extractLsb' 0 w).toInt = (lo.toInt.tdiv dv.toInt).bmod (2 ^ w) := by
    have htr : q2.extractLsb' 0 w = BitVec.setWidth w q2 := by
      apply BitVec.eq_of_toNat_eq
      rw [extractLsb'_toNat_eq, BitVec.toNat_setWidth]
      simp
    rw [htr, BitVec.toInt_setWidth, toNat_bmod_eq_toInt_bmod, hq2_toInt]
  have hr2_toInt : r2.toInt = lo.toInt.tmod dv.toInt := by
    show (num.srem den).toInt = lo.toInt.tmod dv.toInt
    rw [BitVec.toInt_srem, hnum_int, hden_int]
  have hr_lo_toInt : (r2.extractLsb' 0 w).toInt = (lo.toInt.tmod dv.toInt).bmod (2 ^ w) := by
    have htr : r2.extractLsb' 0 w = BitVec.setWidth w r2 := by
      apply BitVec.eq_of_toNat_eq
      rw [extractLsb'_toNat_eq, BitVec.toNat_setWidth]
      simp
    rw [htr, BitVec.toInt_setWidth, toNat_bmod_eq_toInt_bmod, hr2_toInt]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hne
      have hbmod_ne : (lo.toInt.tdiv dv.toInt).bmod (2 ^ w) ≠ lo.toInt.tdiv dv.toInt := by
        intro heq
        apply hne
        apply BitVec.eq_of_toInt_eq
        rw [signExtend_double_toInt w hw1, hq_lo_toInt, hq2_toInt, heq]
      have hnot_lt : ¬ (lo.toInt.tdiv dv.toInt < ((2 ^ (w - 1) : Nat) : Int)) := by
        intro hlt
        exact hbmod_ne ((bmod_eq_self_iff_lt_half w hw1 _ (by omega) (by omega)).mpr hlt)
      have heq_half : lo.toInt.tdiv dv.toInt = ((2 ^ (w - 1) : Nat) : Int) := by omega
      have ⟨ha, hb⟩ := (tdiv_eq_half_iff w hw lo.toInt dv.toInt hlo_ge hlo_lt hdv_ne).mp heq_half
      constructor
      · apply BitVec.eq_of_toInt_eq
        rw [ha, toInt_intMin_eq w hw1]
      · apply BitVec.eq_of_toInt_eq
        rw [hb, toInt_negOne_eq w hw1]
    · rintro ⟨rfl, rfl⟩
      intro heq
      have hti : (BitVec.signExtend (w + w) (q2.extractLsb' 0 w)).toInt = q2.toInt :=
        congrArg BitVec.toInt heq
      rw [signExtend_double_toInt w hw1, hq_lo_toInt, hq2_toInt] at hti
      have hmin := toInt_intMin_eq w hw1
      have hneg := toInt_negOne_eq w hw1
      have hhalf : (BitVec.intMin w).toInt.tdiv (-(1#w)).toInt = ((2 ^ (w - 1) : Nat) : Int) := by
        rw [hmin, hneg, Int.tdiv_neg, Int.tdiv_one]
        omega
      have hlt := (bmod_eq_self_iff_lt_half w hw1 _ (by omega) (by omega)).mp hti
      omega
  · apply BitVec.eq_of_toInt_eq
    rw [hq_lo_toInt, BitVec.toInt_sdiv]
  · apply BitVec.eq_of_toInt_eq
    rw [hr_lo_toInt, BitVec.toInt_srem]
    have hrem_abs : (lo.toInt.tmod dv.toInt).natAbs < dv.toInt.natAbs := by
      rw [Int.natAbs_tmod]
      exact Nat.mod_lt _ (by omega)
    have hdv_abs : (dv.toInt.natAbs : Int) ≤ ((2 ^ (w - 1) : Nat) : Int) := by omega
    have hrem_ge : -((2 ^ (w - 1) : Nat) : Int) ≤ lo.toInt.tmod dv.toInt := by omega
    have hrem_lt : lo.toInt.tmod dv.toInt < ((2 ^ (w - 1) : Nat) : Int) := by omega
    exact bmod_eq_self_of_range w hw1 _ hrem_ge hrem_lt

/-- Concrete 64-bit (`CQO; IDIV r64`) and 32-bit (`CDQ; IDIV r32`) specializations. -/
theorem x64_sdiv64_sext_hi_reduces (lo dv : BitVec 64) (hdv : dv ≠ 0#64) :
    let q2 := (x64SignFill lo ++ lo).sdiv (BitVec.signExtend 128 dv)
    let r2 := (x64SignFill lo ++ lo).srem (BitVec.signExtend 128 dv)
    (BitVec.signExtend 128 (q2.extractLsb' 0 64) ≠ q2 ↔
      (lo = BitVec.intMin 64 ∧ dv = -(1#64))) ∧
    q2.extractLsb' 0 64 = lo.sdiv dv ∧
    r2.extractLsb' 0 64 = lo.srem dv :=
  x64_sdiv_sext_hi_reduces 64 (by omega) lo dv hdv

theorem x64_sdiv32_sext_hi_reduces (lo dv : BitVec 32) (hdv : dv ≠ 0#32) :
    let q2 := (x64SignFill lo ++ lo).sdiv (BitVec.signExtend 64 dv)
    let r2 := (x64SignFill lo ++ lo).srem (BitVec.signExtend 64 dv)
    (BitVec.signExtend 64 (q2.extractLsb' 0 32) ≠ q2 ↔
      (lo = BitVec.intMin 32 ∧ dv = -(1#32))) ∧
    q2.extractLsb' 0 32 = lo.sdiv dv ∧
    r2.extractLsb' 0 32 = lo.srem dv :=
  x64_sdiv_sext_hi_reduces 32 (by omega) lo dv hdv

/-- Negative control 1: when `hi ≠ 0#64` (`hi = 1, lo = 0, dv = 1`), 128-bit `bvudiv` OVERFLOWS
    (`high 64 bits = 1 ≠ 0`), proving the `cur_zero[2]` guard in `verify/leaf_mc_x64_sym.taut` is necessary. -/
theorem x64_udiv64_nonzero_hi_counterexample :
    ((1#64 ++ 0#64).udiv (BitVec.zeroExtend 128 1#64)).extractLsb' 64 64 ≠ 0#64 := by
  decide

/-- Negative control 2: when `hi ≠ x64SignFill(lo)` (`hi = 0, lo = -2, dv = 2`), 128-bit `bvsdiv`
    produces `0x7fffffffffffffff ≠ -(1#64) = (-(2#64)).sdiv 2#64`, proving the `CQO` guard is necessary. -/
theorem x64_sdiv64_non_sext_hi_counterexample :
    ((0#64 ++ (-(2#64))).sdiv (BitVec.signExtend 128 2#64)).extractLsb' 0 64 ≠ (-(2#64)).sdiv 2#64 := by
  decide

/-!
  Z3-Free Independent Certificate Replay (`kova-mc-cert-v2`) Verdict Classifier
  & Shared-Adder `SUBS`/`ADDS` NZCV Bitvector Circuit Soundness (`verify/cert/`).
-/

/-- Exact model of `verify/cert/mc_cert_v2.taut::mc_cert_v2_classify_verdict`. -/
inductive McCertV2Verdict where
  | refinedMachineCode
  | unsupported
  deriving DecidableEq

def mcCertV2ClassifyVerdict
    (schemaV2Ok sealOk objShaOk codeShaOk kirShaOk decodedOk satWitnessOk unsatCertOk : Bool)
    : McCertV2Verdict :=
  if schemaV2Ok && sealOk && objShaOk && codeShaOk && kirShaOk &&
      decodedOk && satWitnessOk && unsatCertOk
  then .refinedMachineCode
  else .unsupported

/-- Fail-closed soundness & necessity theorem for `kova-mc-cert-v2` offline independent replay:
    1. Verdict is `refinedMachineCode` IFF ALL 8 independent obligations hold (`schema_v2`, SHA-256
       seal, `.o` hash, extracted code-span hash, `.kir` hash, strict subset decode, SAT non-vacuity
       witness replay, AND UNSAT `BvCert` replay).
    2. Failing ANY single obligation (legacy v1 receipt, tampered seal, tampered object, tampered
       machine code, tampered KIR, unsupported opcode, bad SAT witness, or swapped/corrupted UNSAT
       certificate) ALWAYS fails closed (`≠ refinedMachineCode`). -/
theorem mc_cert_v2_replay_sound_and_fail_closed
    (schemaV2Ok sealOk objShaOk codeShaOk kirShaOk decodedOk satWitnessOk unsatCertOk : Bool) :
    (mcCertV2ClassifyVerdict schemaV2Ok sealOk objShaOk codeShaOk kirShaOk decodedOk satWitnessOk unsatCertOk
        = .refinedMachineCode ↔
      schemaV2Ok = true ∧ sealOk = true ∧ objShaOk = true ∧ codeShaOk = true ∧
      kirShaOk = true ∧ decodedOk = true ∧ satWitnessOk = true ∧ unsatCertOk = true) ∧
    mcCertV2ClassifyVerdict false sealOk objShaOk codeShaOk kirShaOk decodedOk satWitnessOk unsatCertOk ≠ .refinedMachineCode ∧
    mcCertV2ClassifyVerdict schemaV2Ok false objShaOk codeShaOk kirShaOk decodedOk satWitnessOk unsatCertOk ≠ .refinedMachineCode ∧
    mcCertV2ClassifyVerdict schemaV2Ok sealOk false codeShaOk kirShaOk decodedOk satWitnessOk unsatCertOk ≠ .refinedMachineCode ∧
    mcCertV2ClassifyVerdict schemaV2Ok sealOk objShaOk false kirShaOk decodedOk satWitnessOk unsatCertOk ≠ .refinedMachineCode ∧
    mcCertV2ClassifyVerdict schemaV2Ok sealOk objShaOk codeShaOk false decodedOk satWitnessOk unsatCertOk ≠ .refinedMachineCode ∧
    mcCertV2ClassifyVerdict schemaV2Ok sealOk objShaOk codeShaOk kirShaOk false satWitnessOk unsatCertOk ≠ .refinedMachineCode ∧
    mcCertV2ClassifyVerdict schemaV2Ok sealOk objShaOk codeShaOk kirShaOk decodedOk false unsatCertOk ≠ .refinedMachineCode ∧
    mcCertV2ClassifyVerdict schemaV2Ok sealOk objShaOk codeShaOk kirShaOk decodedOk satWitnessOk false ≠ .refinedMachineCode := by
  cases schemaV2Ok <;> cases sealOk <;> cases objShaOk <;> cases codeShaOk <;>
    cases kirShaOk <;> cases decodedOk <;> cases satWitnessOk <;> cases unsatCertOk <;>
    simp [mcCertV2ClassifyVerdict]

private theorem msb_eq_ge_half (w : Nat) (_hw : 1 ≤ w) (x : BitVec w) :
    x.msb = decide (2 ^ (w - 1) ≤ x.toNat) :=
  BitVec.msb_eq_decide x

/-- Width-parametric soundness of `verify/cert/bv_builder.taut::bv_sub_flags`:
    For EVERY bit width `w ≥ 1` and ALL `a, b : BitVec w`, letting `r := a - b`:
    1. `maj(!a.msb, b.msb, r.msb) = a.ult b` (so ARM64 `C = !ult` is exact `a ≥ᵤ b`),
    2. `r.msb ^^ ((a.msb ^^ b.msb) && (a.msb ^^ r.msb)) = a.slt b` (ARM64 `LT = N ≠ V` is exact `a <ₛ b`),
    3. `((a.msb ^^ b.msb) && (a.msb ^^ r.msb)) = BitVec.ssubOverflow a b`. -/
theorem bv_sub_flags_ult_and_slt_exact (w : Nat) (hw : 1 ≤ w) (a b : BitVec w) :
    let r := a - b
    let ultBit := ((!a.msb) && b.msb) || (((!a.msb) || b.msb) && r.msb)
    let ovfBit := (a.msb != b.msb) && (a.msb != r.msb)
    let sltBit := r.msb != ovfBit
    ultBit = a.ult b ∧
    sltBit = a.slt b ∧
    ovfBit = BitVec.ssubOverflow a b := by
  intro r ultBit ovfBit sltBit
  have h2 := pow2_succ_half w hw
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  have hr_nat : r.toNat = (a.toNat + (2 ^ w - b.toNat)) % 2 ^ w := by
    change (a - b).toNat = _
    rw [BitVec.toNat_sub]
    have : (2 ^ w - b.toNat + a.toNat) = a.toNat + (2 ^ w - b.toNat) := by omega
    rw [this]
  have ha_m := msb_eq_ge_half w hw a
  have hb_m := msb_eq_ge_half w hw b
  have hr_m := msb_eq_ge_half w hw r
  have hr_case :
      (b.toNat ≤ a.toNat → r.toNat = a.toNat - b.toNat) ∧
      (a.toNat < b.toNat → r.toNat = 2 ^ w + a.toNat - b.toNat) := by
    constructor
    · intro hle
      rw [hr_nat]
      have h1 : a.toNat + (2 ^ w - b.toNat) = (a.toNat - b.toNat) + 2 ^ w := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · intro hlt
      rw [hr_nat]
      have h1 : a.toNat + (2 ^ w - b.toNat) = 2 ^ w + a.toNat - b.toNat := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
  have hult : ultBit = a.ult b := by
    change (((!a.msb) && b.msb) || (((!a.msb) || b.msb) && r.msb)) = decide (a.toNat < b.toNat)
    rw [ha_m, hb_m, hr_m]
    by_cases hcmp : a.toNat < b.toNat
    · have hr := hr_case.2 hcmp
      by_cases ha : 2 ^ (w - 1) ≤ a.toNat <;> by_cases hb : 2 ^ (w - 1) ≤ b.toNat <;>
        by_cases hrp : 2 ^ (w - 1) ≤ r.toNat <;> simp [hcmp, ha, hb, hrp] <;> omega
    · have hr := hr_case.1 (by omega)
      by_cases ha : 2 ^ (w - 1) ≤ a.toNat <;> by_cases hb : 2 ^ (w - 1) ≤ b.toNat <;>
        by_cases hrp : 2 ^ (w - 1) ≤ r.toNat <;> simp [hcmp, ha, hb, hrp] <;> omega
  have hovf : ovfBit = BitVec.ssubOverflow a b := by
    change ((a.msb != b.msb) && (a.msb != r.msb)) = BitVec.ssubOverflow a b
    rw [BitVec.ssubOverflow_eq]
    change ((a.msb != b.msb) && (a.msb != r.msb)) =
      ((!a.msb && b.msb && r.msb) || (a.msb && !b.msb && !r.msb))
    cases a.msb <;> cases b.msb <;> cases r.msb <;> rfl
  have hslt : sltBit = a.slt b := by
    change (r.msb != ((a.msb != b.msb) && (a.msb != r.msb))) = decide (a.toInt < b.toInt)
    have ha2 : (2 * a.toNat < 2 ^ w) ↔ ¬ (2 ^ (w - 1) ≤ a.toNat) := by omega
    have hb2 : (2 * b.toNat < 2 ^ w) ↔ ¬ (2 ^ (w - 1) ≤ b.toNat) := by omega
    rw [ha_m, hb_m, hr_m, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
    by_cases hcmp : a.toNat < b.toNat
    · have hr := hr_case.2 hcmp
      by_cases ha : 2 ^ (w - 1) ≤ a.toNat <;> by_cases hb : 2 ^ (w - 1) ≤ b.toNat <;>
        by_cases hrp : 2 ^ (w - 1) ≤ r.toNat <;>
        simp only [ha, hb, hrp, ha2, hb2, decide_true, decide_false, not_true_eq_false, not_false_eq_true,
          ↓reduceIte, Bool.bne_true, Bool.bne_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false] <;>
        first | rfl | (symm; first | exact decide_eq_true (by omega) | exact decide_eq_false (by omega))
    · have hr := hr_case.1 (by omega)
      by_cases ha : 2 ^ (w - 1) ≤ a.toNat <;> by_cases hb : 2 ^ (w - 1) ≤ b.toNat <;>
        by_cases hrp : 2 ^ (w - 1) ≤ r.toNat <;>
        simp only [ha, hb, hrp, ha2, hb2, decide_true, decide_false, not_true_eq_false, not_false_eq_true,
          ↓reduceIte, Bool.bne_true, Bool.bne_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false] <;>
        first | rfl | (symm; first | exact decide_eq_true (by omega) | exact decide_eq_false (by omega))
  exact ⟨hult, hslt, hovf⟩

/-- Width-parametric soundness of `verify/cert/bv_builder.taut::bv_add_flags`:
    For EVERY bit width `w ≥ 1` and ALL `a, b : BitVec w`, letting `r := a + b`:
    1. `maj(a.msb, b.msb, !r.msb) = BitVec.uaddOverflow a b` (exact ARM64 `ADDS` carry `C`),
    2. `(!(a.msb != b.msb)) && (a.msb != r.msb) = BitVec.saddOverflow a b` (exact ARM64 `ADDS` overflow `V`). -/
theorem bv_add_flags_carry_and_ovf_exact (w : Nat) (hw : 1 ≤ w) (a b : BitVec w) :
    let r := a + b
    let carryBit := (a.msb && b.msb) || ((a.msb || b.msb) && (!r.msb))
    let ovfBit := (!(a.msb != b.msb)) && (a.msb != r.msb)
    carryBit = BitVec.uaddOverflow a b ∧
    ovfBit = BitVec.saddOverflow a b := by
  intro r carryBit ovfBit
  have h2 := pow2_succ_half w hw
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  have hr_nat : r.toNat = (a.toNat + b.toNat) % 2 ^ w := BitVec.toNat_add a b
  have ha_m := msb_eq_ge_half w hw a
  have hb_m := msb_eq_ge_half w hw b
  have hr_m := msb_eq_ge_half w hw r
  have hr_case :
      (a.toNat + b.toNat < 2 ^ w → r.toNat = a.toNat + b.toNat) ∧
      (2 ^ w ≤ a.toNat + b.toNat → r.toNat = a.toNat + b.toNat - 2 ^ w) := by
    constructor
    · intro hlt; rw [hr_nat, Nat.mod_eq_of_lt hlt]
    · intro hge
      rw [hr_nat]
      have hsub : a.toNat + b.toNat - 2 ^ w < 2 ^ w := by omega
      have h1 : (a.toNat + b.toNat) % 2 ^ w = (a.toNat + b.toNat - 2 ^ w + 2 ^ w) % 2 ^ w := by
        congr 1; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
  constructor
  · change ((a.msb && b.msb) || ((a.msb || b.msb) && (!r.msb))) = BitVec.uaddOverflow a b
    have huov : BitVec.uaddOverflow a b = decide (2 ^ w ≤ a.toNat + b.toNat) := by
      rw [BitVec.uaddOverflow_eq, BitVec.msb_eq_decide, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
      have hpow1 : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]
      have ha1 : a.toNat % 2 ^ (w + 1) = a.toNat := Nat.mod_eq_of_lt (by omega)
      have hb1 : b.toNat % 2 ^ (w + 1) = b.toNat := Nat.mod_eq_of_lt (by omega)
      rw [ha1, hb1, Nat.mod_eq_of_lt (by omega)]
      simp
    rw [huov, ha_m, hb_m, hr_m]
    by_cases hov : 2 ^ w ≤ a.toNat + b.toNat
    · have hr := hr_case.2 hov
      by_cases ha : 2 ^ (w - 1) ≤ a.toNat <;> by_cases hb : 2 ^ (w - 1) ≤ b.toNat <;>
        by_cases hrp : 2 ^ (w - 1) ≤ r.toNat <;> simp [hov, ha, hb, hrp] <;> omega
    · have hr := hr_case.1 (by omega)
      by_cases ha : 2 ^ (w - 1) ≤ a.toNat <;> by_cases hb : 2 ^ (w - 1) ≤ b.toNat <;>
        by_cases hrp : 2 ^ (w - 1) ≤ r.toNat <;> simp [hov, ha, hb, hrp] <;> omega
  · change ((!(a.msb != b.msb)) && (a.msb != r.msb)) = BitVec.saddOverflow a b
    rw [BitVec.saddOverflow_eq]
    change ((!(a.msb != b.msb)) && (a.msb != r.msb)) =
      ((a.msb == b.msb) && !(r.msb == a.msb))
    cases a.msb <;> cases b.msb <;> cases r.msb <;> rfl

/-!
  Multi-ISA (`x86_64` + `RISC-V 64`) Bitvector Comparison & Flag Soundness Theorems
  for `verify/cert/{bv_x64,bv_rv64}.taut` and `backend/emit/rv/emit_rv_stream.taut`.
-/

private theorem signExtend_toInt_exact (w v : Nat) (hw : 1 ≤ w) (hwv : w ≤ v) (x : BitVec w) :
    (BitVec.signExtend v x).toInt = x.toInt := by
  have h1 := BitVec.toInt_signExtend (w := w) (v := v) x
  have hmin : min v w = w := Nat.min_eq_right hwv
  rw [hmin] at h1
  rw [h1]
  have hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ x.toInt := by
    have h := BitVec.le_toInt x; rw [int_pow2_eq_ofNat] at h; exact h
  have hhi : x.toInt < ((2 ^ (w - 1) : Nat) : Int) := by
    have h : x.toInt < (2 ^ (w - 1) : Int) := BitVec.toInt_lt; rw [int_pow2_eq_ofNat] at h; exact h
  exact bmod_eq_self_of_range w hw x.toInt hlo hhi

private theorem signExtend_toNat_cases (w v : Nat) (hw : 1 ≤ w) (hwv : w ≤ v) (x : BitVec w) :
    (x.toNat < 2 ^ (w - 1) → (BitVec.signExtend v x).toNat = x.toNat) ∧
    (2 ^ (w - 1) ≤ x.toNat → (BitVec.signExtend v x).toNat = 2 ^ v - 2 ^ w + x.toNat) := by
  have hti : (BitVec.signExtend v x).toInt = x.toInt := signExtend_toInt_exact w v hw hwv x
  have h2w := pow2_succ_half w hw
  have hv1 : 1 ≤ v := by omega
  have h2v := pow2_succ_half v hv1
  have hpow_le : 2 ^ w ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hwv
  have hpow_half : 2 ^ (w - 1) ≤ 2 ^ (v - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hx_lt := x.isLt
  have hs_lt := (BitVec.signExtend v x).isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at hti
  constructor
  · intro hlt
    have hc1 : 2 * x.toNat < 2 ^ w := by omega
    simp only [hc1, ↓reduceIte] at hti
    split at hti <;> omega
  · intro hge
    have hc1 : ¬ (2 * x.toNat < 2 ^ w) := by omega
    simp only [hc1, ↓reduceIte] at hti
    split at hti <;> omega

/-- Width-parametric soundness of `BitVec.signExtend` for ALL 10 RV64 comparisons
    (`EQ`, `NE`, `SLT`, `SLE`, `SGT`, `SGE`, `ULT`, `ULE`, `UGT`, `UGE`):
    For EVERY `1 ≤ w ≤ v` and ALL `a, b : BitVec w`, sign-extending both operands to width `v`
    is strictly order-preserving for equality, signed `<`, AND unsigned `<` simultaneously!
    Justifies BOTH `backend/emit/rv/emit_rv_stream.taut::rv64_emit_narrow_cmp_prep` (`addw`/`sext.w`)
    AND `verify/cert/bv_rv64.taut::rv64_bv_cmp` `BvSext` peeling! -/
theorem signExtend_preserves_eq_slt_and_ult (w v : Nat) (hw : 1 ≤ w) (hwv : w ≤ v) (a b : BitVec w) :
    (BitVec.signExtend v a = BitVec.signExtend v b ↔ a = b) ∧
    (BitVec.signExtend v a).slt (BitVec.signExtend v b) = a.slt b ∧
    (BitVec.signExtend v a).ult (BitVec.signExtend v b) = a.ult b := by
  have hta := signExtend_toInt_exact w v hw hwv a
  have htb := signExtend_toInt_exact w v hw hwv b
  have hna := signExtend_toNat_cases w v hw hwv a
  have hnb := signExtend_toNat_cases w v hw hwv b
  have h2w := pow2_succ_half w hw
  have hpow_le : 2 ^ w ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hwv
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      apply BitVec.eq_of_toInt_eq
      have h1 := congrArg BitVec.toInt h
      rw [hta, htb] at h1
      exact h1
    · intro h; rw [h]
  · change decide ((BitVec.signExtend v a).toInt < (BitVec.signExtend v b).toInt) =
      decide (a.toInt < b.toInt)
    rw [hta, htb]
  · change decide ((BitVec.signExtend v a).toNat < (BitVec.signExtend v b).toNat) =
      decide (a.toNat < b.toNat)
    by_cases ha : a.toNat < 2 ^ (w - 1) <;> by_cases hb : b.toNat < 2 ^ (w - 1)
    · rw [hna.1 ha, hnb.1 hb]
    · have hnb2 := hnb.2 (by omega)
      rw [hna.1 ha, hnb2]
      have h1 : a.toNat < 2 ^ v - 2 ^ w + b.toNat := by omega
      have h2 : a.toNat < b.toNat := by omega
      simp [h1, h2]
    · have hna2 := hna.2 (by omega)
      rw [hna2, hnb.1 hb]
      have h1 : ¬ (2 ^ v - 2 ^ w + a.toNat < b.toNat) := by omega
      have h2 : ¬ (a.toNat < b.toNat) := by omega
      simp [h1, h2]
    · have hna2 := hna.2 (by omega)
      have hnb2 := hnb.2 (by omega)
      rw [hna2, hnb2]
      by_cases hlt : a.toNat < b.toNat
      · have h1 : 2 ^ v - 2 ^ w + a.toNat < 2 ^ v - 2 ^ w + b.toNat := by omega
        simp [h1, hlt]
      · have h1 : ¬ (2 ^ v - 2 ^ w + a.toNat < 2 ^ v - 2 ^ w + b.toNat) := by omega
        simp [h1, hlt]

/-- Concrete RV64 32-bit specialization (`addw`/`sext.w` into `x30`/`x31` for `M_CMP_BR` & `M_ICMP_SET`). -/
theorem rv64_sext32_preserves_all_cmp (a b : BitVec 32) :
    (BitVec.signExtend 64 a = BitVec.signExtend 64 b ↔ a = b) ∧
    (BitVec.signExtend 64 a).slt (BitVec.signExtend 64 b) = a.slt b ∧
    (BitVec.signExtend 64 a).ult (BitVec.signExtend 64 b) = a.ult b :=
  signExtend_preserves_eq_slt_and_ult 32 64 (by omega) (by omega) a b

/-- Width-parametric soundness of `BitVec.zeroExtend` peeling for equality and unsigned `<` ONLY. -/
theorem zeroExtend_preserves_eq_and_ult (w v : Nat) (hwv : w ≤ v) (a b : BitVec w) :
    (BitVec.zeroExtend v a = BitVec.zeroExtend v b ↔ a = b) ∧
    (BitVec.zeroExtend v a).ult (BitVec.zeroExtend v b) = a.ult b := by
  have hpow : 2 ^ w ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hwv
  have hza : (BitVec.zeroExtend v a).toNat = a.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt hpow)
  have hzb : (BitVec.zeroExtend v b).toNat = b.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b.isLt hpow)
  constructor
  · constructor
    · intro h
      apply BitVec.eq_of_toNat_eq
      have h1 := congrArg BitVec.toNat h
      rw [hza, hzb] at h1
      exact h1
    · intro h; rw [h]
  · change decide ((BitVec.zeroExtend v a).toNat < (BitVec.zeroExtend v b).toNat) =
      decide (a.toNat < b.toNat)
    rw [hza, hzb]

/-- Negative control: `zeroExtend` does NOT preserve signed `<` (`0xffffffff#32` is `-1 < 0`,
    but `zeroExtend 64 0xffffffff#32 = +4294967295 > 0`), proving `BvZext` MUST NEVER be peeled
    for `SLT`/`BGE`/`BLT` and why RV64 narrow `M_CMP_BR` requires `sext.w` (`addw`). -/
theorem zeroExtend_does_not_preserve_slt_counterexample :
    (BitVec.zeroExtend 64 (0xffffffff#32)).slt (BitVec.zeroExtend 64 (0#32)) ≠
      (0xffffffff#32).slt (0#32) := by
  decide

/-- Exact soundness of `verify/cert/bv_x64.taut::x64_bv_cond` under `bv_sub_flags`:
    In x86_64 `SUB`/`CMP`, `CF = borrow = !arm_c = a.ult b`, `ZF = (a == b)`, `SF = (a - b).msb`,
    `OF = ssubOverflow a b`, so every Intel SDM condition code (`B`, `AE`, `E`, `NE`, `BE`, `A`,
    `L`, `GE`, `LE`, `G`) is bit-exact for EVERY width `w ≥ 1` (`w ∈ {32, 64}`)! -/
theorem bv_x64_sub_and_add_flags_exact (w : Nat) (hw : 1 ≤ w) (a b : BitVec w) :
    let r := a - b
    let cf := ((!a.msb) && b.msb) || (((!a.msb) || b.msb) && r.msb)
    let zf := (r == 0#w)
    let sf := r.msb
    let of := (a.msb != b.msb) && (a.msb != r.msb)
    cf = a.ult b ∧
    (!cf) = !(a.ult b) ∧
    (cf || zf) = a.ule b ∧
    ((!cf) && (!zf)) = b.ult a ∧
    (sf != of) = a.slt b ∧
    (!(sf != of)) = !(a.slt b) ∧
    (zf || (sf != of)) = a.sle b ∧
    ((!zf) && (!(sf != of))) = b.slt a := by
  intro r cf zf sf of
  have hsub := bv_sub_flags_ult_and_slt_exact w hw a b
  have hcf : cf = a.ult b := hsub.1
  have hslt : (sf != of) = a.slt b := hsub.2.1
  have hzf : zf = decide (a = b) := by
    change (a - b == 0#w) = decide (a = b)
    by_cases h : a = b
    · subst h; simp
    · have hne : a - b ≠ 0#w := by
        intro h0
        apply h
        have h1 := congrArg (· + b) h0
        simpa [BitVec.sub_add_cancel] using h1
      have hbf : (a - b == 0#w) = false := beq_false_of_ne hne
      simp [h, hbf]
  have hule : (a.ult b || decide (a = b)) = a.ule b := by
    change (decide (a.toNat < b.toNat) || decide (a = b)) = decide (a.toNat ≤ b.toNat)
    by_cases h : a = b
    · subst h; simp
    · have hne : a.toNat ≠ b.toNat := fun heq => h (BitVec.eq_of_toNat_eq heq)
      by_cases hlt : a.toNat < b.toNat
      · have hle : a.toNat ≤ b.toNat := by omega
        simp [h, hlt, hle]
      · have hnle : ¬ (a.toNat ≤ b.toNat) := by omega
        simp [h, hlt, hnle]
  have hugt : ((!(a.ult b)) && (!decide (a = b))) = b.ult a := by
    change ((!decide (a.toNat < b.toNat)) && (!decide (a = b))) = decide (b.toNat < a.toNat)
    by_cases h : a = b
    · subst h; simp
    · have hne : a.toNat ≠ b.toNat := fun heq => h (BitVec.eq_of_toNat_eq heq)
      by_cases hlt : b.toNat < a.toNat
      · have hnot : ¬ (a.toNat < b.toNat) := by omega
        simp [h, hlt, hnot]
      · have halt : a.toNat < b.toNat := by omega
        simp [h, hlt, halt]
  have hsle : (decide (a = b) || a.slt b) = a.sle b := by
    change (decide (a = b) || decide (a.toInt < b.toInt)) = decide (a.toInt ≤ b.toInt)
    by_cases h : a = b
    · subst h; simp
    · have hne : a.toInt ≠ b.toInt := fun heq => h (BitVec.eq_of_toInt_eq heq)
      by_cases hlt : a.toInt < b.toInt
      · have hle : a.toInt ≤ b.toInt := by omega
        simp [h, hlt, hle]
      · have hnle : ¬ (a.toInt ≤ b.toInt) := by omega
        simp [h, hlt, hnle]
  have hsgt : ((!decide (a = b)) && (!(a.slt b))) = b.slt a := by
    change ((!decide (a = b)) && (!decide (a.toInt < b.toInt))) = decide (b.toInt < a.toInt)
    by_cases h : a = b
    · subst h; simp
    · have hne : a.toInt ≠ b.toInt := fun heq => h (BitVec.eq_of_toInt_eq heq)
      by_cases hlt : b.toInt < a.toInt
      · have hnot : ¬ (a.toInt < b.toInt) := by omega
        simp [h, hlt, hnot]
      · have halt : a.toInt < b.toInt := by omega
        simp [h, hlt, halt]
  rw [hcf, hslt, hzf]
  exact ⟨rfl, rfl, hule, hugt, rfl, rfl, hsle, hsgt⟩

/-!
  5-ISA × 3-Object-Format Extensions (`x86_64-windows` Win64 PE-COFF, `riscv32` ELF32,
  `thumbv7em` Cortex-M4 ELF32): narrow comparison prep, 32-bit APSR overflow/negation flags,
  Thumb `STT_FUNC` LSB=1 validation, Win64 vs SysV ABI disjointness, and Thumb-2 `B<c>.W` offset.
-/

/-- Concrete RV32 & ARM32 narrow-width comparison prep specialization (`i8 -> i32`, `i16 -> i32`):
    Sign-extending both operands to 32 bits (`sxtb`/`sxth` or `slli+srai`) preserves ALL 10
    comparisons (`EQ, NE, SLT, SLE, SGT, SGE, ULT, ULE, UGT, UGE`) bit-exactly!
    Justifies `backend/emit/rv/emit_rv_stream.taut::rv64_emit_narrow_cmp_prep` (RV32 branch)
    and `backend/emit/arm32/emit_arm32.taut::emit_arm32_narrow_cmp_prep`. -/
theorem rv32_sext8_and_sext16_preserves_all_cmp
    (a8 b8 : BitVec 8) (a16 b16 : BitVec 16) :
    ((BitVec.signExtend 32 a8 = BitVec.signExtend 32 b8 ↔ a8 = b8) ∧
     (BitVec.signExtend 32 a8).slt (BitVec.signExtend 32 b8) = a8.slt b8 ∧
     (BitVec.signExtend 32 a8).ult (BitVec.signExtend 32 b8) = a8.ult b8) ∧
    ((BitVec.signExtend 32 a16 = BitVec.signExtend 32 b16 ↔ a16 = b16) ∧
     (BitVec.signExtend 32 a16).slt (BitVec.signExtend 32 b16) = a16.slt b16 ∧
     (BitVec.signExtend 32 a16).ult (BitVec.signExtend 32 b16) = a16.ult b16) :=
  ⟨signExtend_preserves_eq_slt_and_ult 8 32 (by omega) (by omega) a8 b8,
   signExtend_preserves_eq_slt_and_ult 16 32 (by omega) (by omega) a16 b16⟩

private theorem ssubOverflow_zero_iff_intMin (w : Nat) (hw : 1 ≤ w) (x : BitVec w) :
    BitVec.ssubOverflow (0#w) x = (x == BitVec.intMin w) := by
  have h2 := pow2_succ_half w hw
  have hx_lt := x.isLt
  have hpow_pos : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  have hmin_nat : (BitVec.intMin w).toNat = 2 ^ (w - 1) := by
    rw [BitVec.toNat_intMin]
    exact Nat.mod_eq_of_lt (by omega)
  have hsub := bv_sub_flags_ult_and_slt_exact w hw (0#w) x
  rw [← hsub.2.2]
  have h0m : (0#w).msb = false := by simp
  have hxm := msb_eq_ge_half w hw x
  have hrm := msb_eq_ge_half w hw (0#w - x)
  have hr_nat : (0#w - x).toNat = (2 ^ w - x.toNat) % 2 ^ w := by
    rw [BitVec.toNat_sub]
    simp
  rw [h0m, hxm, hrm]
  by_cases hx0 : x.toNat = 0
  · have hneq : x ≠ BitVec.intMin w := by
      intro h; have := congrArg BitVec.toNat h; omega
    have hbf : (x == BitVec.intMin w) = false := beq_false_of_ne hneq
    have h1 : ¬ (2 ^ (w - 1) ≤ x.toNat) := by omega
    simp [h1, hbf]
  · have hr_eq : (0#w - x).toNat = 2 ^ w - x.toNat := by
      rw [hr_nat]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hr_eq]
    by_cases hhalf : x.toNat = 2 ^ (w - 1)
    · have heq : x = BitVec.intMin w := BitVec.eq_of_toNat_eq (by omega)
      simp [heq, hmin_nat]
      omega
    · have hneq : x ≠ BitVec.intMin w := by
        intro h; have := congrArg BitVec.toNat h; omega
      have hbf : (x == BitVec.intMin w) = false := beq_false_of_ne hneq
      by_cases hge : 2 ^ (w - 1) ≤ x.toNat
      · have hnot : ¬ (2 ^ (w - 1) ≤ 2 ^ w - x.toNat) := by omega
        simp [hge, hnot, hbf]
      · simp [hge, hbf]

/-- Exact 32-bit Thumb-2 APSR `N, Z, C, V` soundness for `ADDS.W`, `SUBS.W`/`CMP`, and `RSBS.W #0`:
    Justifies `verify/cert/bv_arm32.taut` AND the overflow-trapping fixes in
    `backend/emit/arm32/emit_arm32.taut` (`M_ADD_OVF`, `M_SUB_OVF`, `M_NEG_OVF` via `t32_rsbs_imm0`
    + `bvc.w +6; udf`): `RSBS.W Rd, Rn, #0` sets `V = 1 ↔ Rn == INT32_MIN` (`0x80000000`). -/
theorem arm32_bv32_ovf_and_cmp_flags_exact (a b x : BitVec 32) :
    let ra := a + b
    let ca := (a.msb && b.msb) || ((a.msb || b.msb) && (!ra.msb))
    let va := (!(a.msb != b.msb)) && (a.msb != ra.msb)
    let rs := a - b
    let ults := ((!a.msb) && b.msb) || (((!a.msb) || b.msb) && rs.msb)
    let vs := (a.msb != b.msb) && (a.msb != rs.msb)
    let slts := rs.msb != vs
    let rneg := 0#32 - x
    let vneg := ((0#32).msb != x.msb) && ((0#32).msb != rneg.msb)
    ca = BitVec.uaddOverflow a b ∧
    va = BitVec.saddOverflow a b ∧
    (!ults) = !a.ult b ∧
    slts = a.slt b ∧
    vs = BitVec.ssubOverflow a b ∧
    vneg = (x == BitVec.intMin 32) := by
  intro ra ca va rs ults vs slts rneg vneg
  have ha := bv_add_flags_carry_and_ovf_exact 32 (by omega) a b
  have hs := bv_sub_flags_ult_and_slt_exact 32 (by omega) a b
  have hn := bv_sub_flags_ult_and_slt_exact 32 (by omega) 0#32 x
  have hmin := ssubOverflow_zero_iff_intMin 32 (by omega) x
  refine ⟨ha.1, ha.2, ?_, hs.2.1, hs.2.2, ?_⟩
  · exact congrArg Bool.not hs.1
  · exact hn.2.2.trans hmin

/-- Exact model of `verify/leaf_mc_arm32.taut::arm32_validate_thumb_func_addr`. -/
def arm32ValidateThumbFuncAddr (stInfo stValue : Nat) : Option Nat :=
  if stInfo % 16 != 2 then none
  else if stValue % 2 == 0 then none
  else some (stValue - 1)

/-- Fail-closed AAELF32 Thumb `STT_FUNC` LSB=1 contract:
    1. Every valid even code offset `off` encoded with Thumb LSB=1 (`off + 1`) roundtrips to `some off`,
    2. Any even `st_value` (`LSB = 0`, missing Thumb bit) is ALWAYS rejected (`none`),
    3. Any non-`STT_FUNC` (`st_info & 15 ≠ 2`) symbol is ALWAYS rejected (`none`). -/
theorem arm32_thumb_func_lsb_roundtrip_and_reject_even (stInfo off stValue : Nat) :
    (stInfo % 16 = 2 → off % 2 = 0 →
      arm32ValidateThumbFuncAddr stInfo (off + 1) = some off ∧ (off + 1) % 2 = 1) ∧
    (stValue % 2 = 0 → arm32ValidateThumbFuncAddr stInfo stValue = none) ∧
    (stInfo % 16 ≠ 2 → arm32ValidateThumbFuncAddr stInfo stValue = none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hi hoff
    unfold arm32ValidateThumbFuncAddr
    have hodd : (off + 1) % 2 = 1 := by omega
    simp [hi, hodd]
  · intro hev
    unfold arm32ValidateThumbFuncAddr
    by_cases hi : stInfo % 16 = 2 <;> simp [hi, hev]
  · intro hne
    unfold arm32ValidateThumbFuncAddr
    simp [hne]

/-- Exact models of `verify/leaf_mc_x64.taut::X64CallConv.{arg_reg, is_forbidden_body_reg}`. -/
def x64SysVArgReg (idx : Nat) : Option Nat :=
  match idx with
  | 0 => some 7
  | 1 => some 6
  | 2 => some 2
  | 3 => some 1
  | 4 => some 8
  | 5 => some 9
  | _ => none

def x64Win64ArgReg (idx : Nat) : Option Nat :=
  match idx with
  | 0 => some 1
  | 1 => some 2
  | 2 => some 8
  | 3 => some 9
  | _ => none

def x64Win64ForbiddenBodyReg (r : Nat) : Bool :=
  r == 3 || r == 4 || r == 5 || r == 6 || r == 7 || (decide (12 ≤ r) && decide (r ≤ 15))

/-- Formal ABI disjointness between SysV AMD64 (`rdi,rsi,rdx,rcx,r8,r9`) and Microsoft Win64
    (`rcx,rdx,r8,r9`, with `rdi`/`rsi` non-volatile):
    1. Every Win64 parameter slot `0..3` maps to a strictly different GPR than SysV,
    2. Every Win64 parameter slot `≥ 4` is rejected (`none`),
    3. SysV `arg0 = rdi(7)` and `arg1 = rsi(6)` are BOTH strictly forbidden callee-saved regs
       in Win64 leaf bodies, whereas all 4 Win64 parameter regs `{1, 2, 8, 9}` are permitted. -/
theorem win64_sysv_abi_disjoint_and_callee_saved (idx : Nat) :
    (idx < 4 → x64Win64ArgReg idx ≠ x64SysVArgReg idx) ∧
    (4 ≤ idx → x64Win64ArgReg idx = none) ∧
    x64Win64ForbiddenBodyReg 7 = true ∧
    x64Win64ForbiddenBodyReg 6 = true ∧
    x64Win64ForbiddenBodyReg 1 = false ∧
    x64Win64ForbiddenBodyReg 2 = false ∧
    x64Win64ForbiddenBodyReg 8 = false ∧
    x64Win64ForbiddenBodyReg 9 = false := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro hlt
    match idx, hlt with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
  · intro hge
    cases idx with
    | zero => omega
    | succ n1 =>
      cases n1 with
      | zero => omega
      | succ n2 =>
        cases n2 with
        | zero => omega
        | succ n3 =>
          cases n3 with
          | zero => omega
          | succ _ => rfl

/-- Thumb-2 T3 `B<c>.W` 20-bit halfword offset encode/decode roundtrip + `emit_arm32_ovf_trap`
    (`bvc.w +6` with `rel_hw = 1`, skipping 2-byte `udf` `0xDEFE` at `pos + 4`). -/
def arm32EncodeT32BCondW (cond : BitVec 4) (rel20 : BitVec 20) : BitVec 32 :=
  (0b11110#5 ++ rel20.extractLsb' 19 1 ++ cond ++ rel20.extractLsb' 11 6) ++
  (0b10#2 ++ rel20.extractLsb' 17 1 ++ 0b0#1 ++ rel20.extractLsb' 18 1 ++ rel20.extractLsb' 0 11)

def arm32DecodeT32BCondRel20 (w : BitVec 32) : BitVec 20 :=
  w.extractLsb' 26 1 ++ w.extractLsb' 11 1 ++ w.extractLsb' 13 1 ++
  w.extractLsb' 16 6 ++ w.extractLsb' 0 11

theorem arm32_t32_bcond_and_b_offset_roundtrip (cond : BitVec 4) (rel20 : BitVec 20) :
    let w := arm32EncodeT32BCondW cond rel20
    arm32DecodeT32BCondRel20 w = rel20 ∧
    w.extractLsb' 22 4 = cond ∧
    (arm32DecodeT32BCondRel20 (arm32EncodeT32BCondW 7#4 1#20)).toInt * 2 + 4 = 6 := by
  refine ⟨?_, ?_, by decide⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro i
    simp only [arm32DecodeT32BCondRel20, arm32EncodeT32BCondW, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb']
    by_cases h11 : i < 11
    · have h16 : i < 16 := by omega
      simp [h11, h16]
    · by_cases h17 : i < 17
      · have hs6 : i - 11 < 6 := by omega
        have he : 11 + (i - 11) = i := by omega
        have hlt20 : i < 20 := by omega
        have hge16 : ¬ (16 + (i - 11) < 16) := by omega
        simp [h11, hs6, hge16, he, hlt20]
      · by_cases h18 : i < 18
        · have hi : i = 17 := by omega
          subst hi
          simp
        · by_cases h19 : i < 19
          · have hi : i = 18 := by omega
            subst hi
            simp
          · by_cases h20 : i < 20
            · have hi : i = 19 := by omega
              subst hi
              simp
            · simp [h11, h20]
  · apply BitVec.eq_of_getLsbD_eq
    intro i
    simp only [arm32EncodeT32BCondW, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h4 : i < 4
    · have hge16 : ¬ (22 + i < 16) := by omega
      have hge6 : ¬ (22 + i - 16 < 6) := by omega
      have hidx : 22 + i - 16 - 6 = i := by omega
      simp [h4, hge16, hge6, hidx]
    · simp [h4]

/-!
  Bounded Byte-Window Little-Endian Memory Refinement & Narrow-Memory Backend Fix Theorems:
  1. `le32_store_byte1_overwrite_reload_exact`: little-endian 32-bit store + byte+1 overwrite + reload
     exact bitfield equivalence (plus drop/offset-tamper negative controls).
  2. `narrow_load_sext_vs_zext_disjoint`: sign-extending vs zero-extending 8b/16b loads strictly
     diverge on every MSB=1 byte/halfword (justifies RV `rv_enc_load_int` Fix-1 & tamper negatives).
  3. `mem_window_access_bounds_sound`: exact model of `verify/cert/bv_mem.taut::mem_window_access_valid`.
  4. `narrow_shift_norm_lshr_ashr_exact`: proves `isel_norm_narrow_shift_lhs` Fix-4 across all 5 ISAs.
  5. `a64_x64_narrow_cmp_sext_and_sub_flags_exact`: proves AArch64 `emit_a64_narrow_cmp_prep` Fix-2
     and x86_64 native `cmpb`/`cmpw` `x64_emit_cmp_rr_bw` Fix-3!
-/

/-- Little-endian 4-byte reconstruction (`b3 ++ b2 ++ b1 ++ b0`). -/
def loadLe32 (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  ((b3 ++ b2) ++ b1) ++ b0

/-- Little-endian 2-byte reconstruction (`b1 ++ b0`). -/
def loadLe16 (b0 b1 : BitVec 8) : BitVec 16 :=
  b1 ++ b0

private theorem bv_getLsbD_of_ge {w : Nat} (x : BitVec w) (i : Nat) (h : w ≤ i) :
    x.getLsbD i = false := by
  have hlt : x.toNat < 2 ^ i :=
    Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h)
  simp [BitVec.getLsbD, Nat.testBit_lt_two_pow hlt]

private theorem mask_ffff00ff_bit_true_lo (i : Nat) (h : i < 8) :
    (0xFFFF00FF#32).getLsbD i = true := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem mask_ffff00ff_bit_false_mid (i : Nat) (h1 : 8 ≤ i) (h2 : i < 16) :
    (0xFFFF00FF#32).getLsbD i = false := by
  have : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem mask_ffff00ff_bit_true_hi (i : Nat) (h1 : 16 ≤ i) (h2 : i < 32) :
    (0xFFFF00FF#32).getLsbD i = true := by
  have : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
         i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact little-endian byte-level memory overlap theorem (`store_load_overlap_u32`):
    1. Splitting a 32-bit word into 4 LE bytes and reloading recovers the exact word (likewise 16-bit),
    2. Storing `v : BitVec 32` at `[p+0..p+3]`, overwriting byte `[p+1]` with `nb : BitVec 8`, and
       reloading `u32` at `[p+0]` equals `(v &&& 0xFFFF00FF#32) ||| (zeroExtend 32 nb <<< 8)`,
    3. Tampering the overwrite offset from `p+1` to `p+2` strictly changes the reloaded word! -/
theorem le32_store_byte1_overwrite_reload_exact (v : BitVec 32) (nb : BitVec 8) (h : BitVec 16) :
    let b0 := v.extractLsb' 0 8
    let b1 := v.extractLsb' 8 8
    let b2 := v.extractLsb' 16 8
    let b3 := v.extractLsb' 24 8
    let h0 := h.extractLsb' 0 8
    let h1 := h.extractLsb' 8 8
    loadLe32 b0 b1 b2 b3 = v ∧
    loadLe16 h0 h1 = h ∧
    loadLe32 b0 nb b2 b3 = ((v &&& 0xFFFF00FF#32) ||| ((BitVec.zeroExtend 32 nb) <<< 8)) ∧
    loadLe32 (0#8) (0xA5#8) (0#8) (0#8) ≠ loadLe32 (0#8) (0#8) (0xA5#8) (0#8) := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro i
    simp only [loadLe32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h8 : i < 8
    · simp [h8]
    · by_cases h16 : i < 16
      · have hs : i - 8 < 8 := by omega
        have he : 8 + (i - 8) = i := by omega
        simp [h8, hs, he]
      · by_cases h24 : i < 24
        · have hs1 : ¬ (i - 8 < 8) := by omega
          have hs2 : i - 8 - 8 < 8 := by omega
          have he : 16 + (i - 8 - 8) = i := by omega
          simp [h8, hs1, hs2, he]
        · by_cases h32 : i < 32
          · have hs1 : ¬ (i - 8 < 8) := by omega
            have hs2 : ¬ (i - 8 - 8 < 8) := by omega
            have hs3 : i - 8 - 8 - 8 < 8 := by omega
            have he : 24 + (i - 8 - 8 - 8) = i := by omega
            simp [h8, hs1, hs2, hs3, he]
          · have hs1 : ¬ (i - 8 < 8) := by omega
            have hs2 : ¬ (i - 8 - 8 < 8) := by omega
            have hs3 : ¬ (i - 8 - 8 - 8 < 8) := by omega
            have hge : ¬ (i < 32) := h32
            simp [h8, hs1, hs2, hs3, hge]
  · apply BitVec.eq_of_getLsbD_eq
    intro i
    simp only [loadLe16, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h8 : i < 8
    · simp [h8]
    · by_cases h16 : i < 16
      · have hs : i - 8 < 8 := by omega
        have he : 8 + (i - 8) = i := by omega
        simp [h8, hs, he]
      · have hs : ¬ (i - 8 < 8) := by omega
        simp [h8, hs, h16]
  · apply BitVec.eq_of_getLsbD_eq
    intro i
    simp only [loadLe32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
      BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
    by_cases h8 : i < 8
    · have h32 : i < 32 := by omega
      have hm : (0xFFFF00FF#32)[i] = true := mask_ffff00ff_bit_true_lo i h8
      simp [h8, h32, hm]
    · by_cases h16 : i < 16
      · have h32 : i < 32 := by omega
        have hs : i - 8 < 8 := by omega
        have h32s : i - 8 < 32 := by omega
        have hm : (0xFFFF00FF#32)[i] = false := mask_ffff00ff_bit_false_mid i (by omega) h16
        simp [h8, h32, hs, h32s, hm]
      · by_cases h24 : i < 24
        · have h32 : i < 32 := by omega
          have hs1 : ¬ (i - 8 < 8) := by omega
          have hs2 : i - 8 - 8 < 8 := by omega
          have he : 16 + (i - 8 - 8) = i := by omega
          have hnb : nb.getLsbD (i - 8) = false := bv_getLsbD_of_ge nb (i - 8) (by omega)
          have hm : (0xFFFF00FF#32)[i] = true := mask_ffff00ff_bit_true_hi i (by omega) h32
          simp [h8, h32, hs1, hs2, he, hnb, hm]
        · by_cases h32 : i < 32
          · have hs1 : ¬ (i - 8 < 8) := by omega
            have hs2 : ¬ (i - 8 - 8 < 8) := by omega
            have hs3 : i - 8 - 8 - 8 < 8 := by omega
            have he : 24 + (i - 8 - 8 - 8) = i := by omega
            have hnb : nb.getLsbD (i - 8) = false := bv_getLsbD_of_ge nb (i - 8) (by omega)
            have hm : (0xFFFF00FF#32)[i] = true := mask_ffff00ff_bit_true_hi i (by omega) h32
            simp [h8, h32, hs1, hs2, hs3, he, hnb, hm]
          · have hs1 : ¬ (i - 8 < 8) := by omega
            have hs2 : ¬ (i - 8 - 8 < 8) := by omega
            have hs3 : ¬ (i - 8 - 8 - 8 < 8) := by omega
            simp [h8, h32, hs1, hs2, hs3]

private theorem sext_eq_zext_iff_msb_false (w v : Nat) (_hw : 1 ≤ w) (hlt : w < v) (x : BitVec w) :
    BitVec.signExtend v x = BitVec.zeroExtend v x ↔ x.msb = false := by
  constructor
  · intro heq
    have hbit := congrArg (fun bv => bv.getLsbD w) heq
    rw [BitVec.getLsbD_signExtend, BitVec.zeroExtend, BitVec.getLsbD_setWidth] at hbit
    have hnw : ¬ (w < w) := by omega
    have hge : x.getLsbD w = false := bv_getLsbD_of_ge x w (by omega)
    simp only [hlt, decide_true, Bool.true_and, hnw, ↓reduceIte, hge] at hbit
    exact hbit
  · intro hmsb
    apply BitVec.eq_of_getLsbD_eq
    intro i
    rw [BitVec.getLsbD_signExtend, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
    by_cases hi : i < v
    · by_cases hw_i : i < w
      · simp [hi, hw_i]
      · have hge : x.getLsbD i = false := bv_getLsbD_of_ge x i (by omega)
        simp [hi, hw_i, hmsb, hge]
    · simp [hi]

/-- Exact disjointness of sign-extending vs zero-extending narrow memory loads (`ldrsb` vs `ldrb`,
    `lb` vs `lbu`, `movsx` vs `movzx`):
    1. 8-bit and 16-bit `signExtend 32` equals `zeroExtend 32` iff `msb = false`,
    2. For ANY `b0, b1 : BitVec 8` with `b1.msb = true`, `load_sum_u8_i8` (`zext b0 + sext b1`)
       strictly differs from `zext b0 + zext b1`,
    3. Concrete RV64/RV32 Fix-1 refutation witness: `(signExtend 64 0x80#8) >>> 1 ≠ (zeroExtend 64 0x80#8) >>> 1`
       (proving `rv_enc_load_int` MUST emit `lbu`/`lhu` instead of `lb`/`lh`!). -/
theorem narrow_load_sext_vs_zext_disjoint (b0 b1 : BitVec 8) (h : BitVec 16) :
    (BitVec.signExtend 32 b1 = BitVec.zeroExtend 32 b1 ↔ b1.msb = false) ∧
    (BitVec.signExtend 32 h = BitVec.zeroExtend 32 h ↔ h.msb = false) ∧
    (b1.msb = true →
      BitVec.zeroExtend 32 b0 + BitVec.signExtend 32 b1 ≠
      BitVec.zeroExtend 32 b0 + BitVec.zeroExtend 32 b1) ∧
    ((BitVec.signExtend 64 (0x80#8)) >>> 1 ≠ (BitVec.zeroExtend 64 (0x80#8)) >>> 1) ∧
    ((BitVec.signExtend 64 (0x8000#16)) >>> 1 ≠ (BitVec.zeroExtend 64 (0x8000#16)) >>> 1) := by
  refine ⟨sext_eq_zext_iff_msb_false 8 32 (by omega) (by omega) b1,
          sext_eq_zext_iff_msb_false 16 32 (by omega) (by omega) h,
          ?_, by decide, by decide⟩
  intro hmsb heq
  have hcancel : BitVec.signExtend 32 b1 = BitVec.zeroExtend 32 b1 := by
    have h1 := congrArg (fun z => z - BitVec.zeroExtend 32 b0) heq
    simpa [BitVec.add_comm] using h1
  have hf := (sext_eq_zext_iff_msb_false 8 32 (by omega) (by omega) b1).mp hcancel
  rw [hmsb] at hf
  cases hf

/-- Exact model of `verify/cert/bv_mem.taut::mem_window_access_valid`. -/
def memWindowAccessValid (off nbytes winLen : Int) : Bool :=
  decide (0 ≤ off) &&
  (decide (nbytes = 1) || decide (nbytes = 2) || decide (nbytes = 4) || decide (nbytes = 8)) &&
  decide (0 ≤ winLen) &&
  decide (winLen ≤ 64) &&
  decide (off + nbytes ≤ winLen)

/-- Bounded byte-window access bounds soundness (pins `verify/cert/bv_mem.taut::mem_window_access_valid`):
    1. Every accepted access `[off, off + nbytes)` lies strictly inside `[0, winLen)` with valid width,
    2. Negative offsets, out-of-window accesses, or oversized windows (`> 64`) ALWAYS fail closed (`false`),
    3. `swap_pair_i32` slots `[0, 4)` and `[4, 8)` are both valid in `winLen = 8` and strictly disjoint. -/
theorem mem_window_access_bounds_sound (off nbytes winLen i : Int) :
    (memWindowAccessValid off nbytes winLen = true →
      0 ≤ off ∧ 1 ≤ nbytes ∧ nbytes ≤ 8 ∧ off + nbytes ≤ winLen ∧ winLen ≤ 64 ∧
      (off ≤ i → i < off + nbytes → 0 ≤ i ∧ i < winLen)) ∧
    (off < 0 → memWindowAccessValid off nbytes winLen = false) ∧
    (off + nbytes > winLen → memWindowAccessValid off nbytes winLen = false) ∧
    (memWindowAccessValid 0 4 8 = true ∧ memWindowAccessValid 4 4 8 = true ∧
      (0 ≤ i → i < 4 → ¬ (4 ≤ i ∧ i < 8))) := by
  refine ⟨?_, ?_, ?_, by decide, by decide, ?_⟩
  · intro h
    unfold memWindowAccessValid at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hoff, hnb⟩, _⟩, hwl⟩, hbound⟩
    have hnb1 : 1 ≤ nbytes ∧ nbytes ≤ 8 := by rcases hnb with ((rfl | rfl) | rfl) | rfl <;> omega
    refine ⟨hoff, hnb1.1, hnb1.2, hbound, hwl, fun hi1 hi2 => ⟨by omega, by omega⟩⟩
  · intro hneg
    unfold memWindowAccessValid
    have hnot : ¬ (0 ≤ off) := by omega
    simp [hnot]
  · intro hoob
    unfold memWindowAccessValid
    have hnot : ¬ (off + nbytes ≤ winLen) := by omega
    simp [hnot]
  · intro _ hlt ⟨hge, _⟩
    omega

private theorem narrow_lshr_norm_exact (bw W : Nat) (_hbw : 1 ≤ bw) (hle : bw ≤ W)
    (hi : BitVec (W - bw)) (x : BitVec bw) (s : Nat) (_hs : s < bw) :
    let raw : BitVec W := (hi ++ x).cast (by omega)
    let norm : BitVec W := BitVec.zeroExtend W (raw.extractLsb' 0 bw)
    (norm >>> s).extractLsb' 0 bw = x >>> s := by
  intro raw norm
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [norm, raw, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases hi_bw : i < bw
  · by_cases his : s + i < bw
    · have hisW : s + i < W := by omega
      simp [hi_bw, his, hisW]
    · have hge : x.getLsbD (s + i) = false := bv_getLsbD_of_ge x (s + i) (by omega)
      simp [hi_bw, his, hge]
  · simp [hi_bw]

private theorem narrow_ashr_norm_exact (bw W : Nat) (hbw : 1 ≤ bw) (hle : bw ≤ W)
    (hi : BitVec (W - bw)) (x : BitVec bw) (s : Nat) (hs : s < bw) :
    let raw : BitVec W := (hi ++ x).cast (by omega)
    let norm : BitVec W := BitVec.signExtend W (raw.extractLsb' 0 bw)
    (norm.sshiftRight s).extractLsb' 0 bw = x.sshiftRight s := by
  intro raw norm
  have hraw_low : raw.extractLsb' 0 bw = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro j
    simp only [raw, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases hj : j < bw
    · simp [hj]
    · simp [hj]
  have hnorm_msb : norm.msb = x.msb := by
    simp only [norm, hraw_low, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
    have hW1 : W - 1 < W := by omega
    by_cases hlt : W - 1 < bw
    · have heq : W = bw := by omega
      subst heq
      simp [hW1]
    · simp [hW1, hlt]
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_sshiftRight]
  by_cases hi_bw : i < bw
  · have hnotW : ¬ (W ≤ i) := by omega
    have hnotBw : ¬ (bw ≤ i) := by omega
    simp only [hi_bw, hnotW, hnotBw, decide_true, decide_false, Bool.true_and, Bool.not_false, Nat.zero_add]
    by_cases his : s + i < bw
    · have hisW : s + i < W := by omega
      have hget : norm.getLsbD (s + i) = x.getLsbD (s + i) := by
        simp only [norm, hraw_low, BitVec.getLsbD_signExtend, hisW, his, decide_true, Bool.true_and, ↓reduceIte]
      simp only [his, hisW, ↓reduceIte]
      intro _
      exact hget
    · by_cases hisW : s + i < W
      · have hget : norm.getLsbD (s + i) = x.msb := by
          simp only [norm, hraw_low, BitVec.getLsbD_signExtend, hisW, decide_true, Bool.true_and, his, ↓reduceIte]
        simp only [his, hisW, ↓reduceIte]
        intro _
        exact hget
      · simp [his, hisW, hnorm_msb]
  · simp [hi_bw]

/-- Soundness of `backend/codegen/isel_helpers.taut::isel_norm_narrow_shift_lhs` (Fix-4 across ALL 5 ISAs):
    Normalizing narrow `< 32`-bit right-shift LHS (`M_ZEXT` for `OP_LSHR`, `M_SEXT` for `OP_ASHR`)
    to native register width (`64` on AArch64/x86_64/RV64, `32` on RV32/ARMv7-M) eliminates dirty
    upper-bit corruption for ALL `i1`/`i8`/`i16` values and in-bounds shift counts (`s < bw`), plus
    concrete negative controls witnessing both un-normalized bugs (`255+1 = 256 >> 1` & `0x80 >>s 1`)! -/
theorem narrow_shift_norm_lshr_ashr_exact
    (h8_64 : BitVec 56) (h16_64 : BitVec 48) (h8_32 : BitVec 24) (h16_32 : BitVec 16)
    (x8 : BitVec 8) (x16 : BitVec 16) (s8 s16 : Nat) (hs8 : s8 < 8) (hs16 : s16 < 16) :
    ((BitVec.zeroExtend 64 ((h8_64 ++ x8).extractLsb' 0 8)) >>> s8).extractLsb' 0 8 = x8 >>> s8 ∧
    ((BitVec.signExtend 64 ((h8_64 ++ x8).extractLsb' 0 8)).sshiftRight s8).extractLsb' 0 8 = x8.sshiftRight s8 ∧
    ((BitVec.zeroExtend 64 ((h16_64 ++ x16).extractLsb' 0 16)) >>> s16).extractLsb' 0 16 = x16 >>> s16 ∧
    ((BitVec.signExtend 64 ((h16_64 ++ x16).extractLsb' 0 16)).sshiftRight s16).extractLsb' 0 16 = x16.sshiftRight s16 ∧
    ((BitVec.zeroExtend 32 ((h8_32 ++ x8).extractLsb' 0 8)) >>> s8).extractLsb' 0 8 = x8 >>> s8 ∧
    ((BitVec.signExtend 32 ((h8_32 ++ x8).extractLsb' 0 8)).sshiftRight s8).extractLsb' 0 8 = x8.sshiftRight s8 ∧
    ((BitVec.zeroExtend 32 ((h16_32 ++ x16).extractLsb' 0 16)) >>> s16).extractLsb' 0 16 = x16 >>> s16 ∧
    ((BitVec.signExtend 32 ((h16_32 ++ x16).extractLsb' 0 16)).sshiftRight s16).extractLsb' 0 16 = x16.sshiftRight s16 ∧
    ((0x100#64 >>> 1).extractLsb' 0 8 ≠ (0x00#8 >>> 1)) ∧
    (((0x0000000000000080#64).sshiftRight 1).extractLsb' 0 8 ≠ (0x80#8).sshiftRight 1) := by
  exact ⟨
    narrow_lshr_norm_exact 8 64 (by omega) (by omega) h8_64 x8 s8 hs8,
    narrow_ashr_norm_exact 8 64 (by omega) (by omega) h8_64 x8 s8 hs8,
    narrow_lshr_norm_exact 16 64 (by omega) (by omega) h16_64 x16 s16 hs16,
    narrow_ashr_norm_exact 16 64 (by omega) (by omega) h16_64 x16 s16 hs16,
    narrow_lshr_norm_exact 8 32 (by omega) (by omega) h8_32 x8 s8 hs8,
    narrow_ashr_norm_exact 8 32 (by omega) (by omega) h8_32 x8 s8 hs8,
    narrow_lshr_norm_exact 16 32 (by omega) (by omega) h16_32 x16 s16 hs16,
    narrow_ashr_norm_exact 16 32 (by omega) (by omega) h16_32 x16 s16 hs16,
    by decide,
    by decide
  ⟩

/-- Unified soundness of AArch64 `emit_a64_narrow_cmp_prep` (Fix-2: `SBFM Xd, Xn, #0, #(bw-1)`) AND
    x86_64 `x64_emit_cmp_rr_bw` (Fix-3: native 8-bit `38 /r` `cmpb` & 16-bit `66 39 /r` `cmpw`, plus
    `i1` sign-extended compare):
    1. AArch64 `signExtend 64` of `i1`, `i8`, and `i16` preserves ALL 10 comparisons (`EQ..UGE`),
    2. x86_64 native 8-bit and 16-bit `SUB`/`CMP` flags (`CF`, `ZF`, `SF`, `OF`) match `ult`/`slt`/`=`
       bit-exactly with zero interference from dirty upper bits (`ra[63:bw]`, `rb[63:bw]`)! -/
theorem a64_x64_narrow_cmp_sext_and_sub_flags_exact
    (a1 b1 : BitVec 1) (a8 b8 : BitVec 8) (a16 b16 : BitVec 16) :
    ((BitVec.signExtend 64 a1 = BitVec.signExtend 64 b1 ↔ a1 = b1) ∧
     (BitVec.signExtend 64 a1).slt (BitVec.signExtend 64 b1) = a1.slt b1 ∧
     (BitVec.signExtend 64 a1).ult (BitVec.signExtend 64 b1) = a1.ult b1) ∧
    ((BitVec.signExtend 64 a8 = BitVec.signExtend 64 b8 ↔ a8 = b8) ∧
     (BitVec.signExtend 64 a8).slt (BitVec.signExtend 64 b8) = a8.slt b8 ∧
     (BitVec.signExtend 64 a8).ult (BitVec.signExtend 64 b8) = a8.ult b8) ∧
    ((BitVec.signExtend 64 a16 = BitVec.signExtend 64 b16 ↔ a16 = b16) ∧
     (BitVec.signExtend 64 a16).slt (BitVec.signExtend 64 b16) = a16.slt b16 ∧
     (BitVec.signExtend 64 a16).ult (BitVec.signExtend 64 b16) = a16.ult b16) ∧
    (let r8 := a8 - b8
     let cf8 := ((!a8.msb) && b8.msb) || (((!a8.msb) || b8.msb) && r8.msb)
     let sf8 := r8.msb
     let of8 := (a8.msb != b8.msb) && (a8.msb != r8.msb)
     cf8 = a8.ult b8 ∧ (sf8 != of8) = a8.slt b8) ∧
    (let r16 := a16 - b16
     let cf16 := ((!a16.msb) && b16.msb) || (((!a16.msb) || b16.msb) && r16.msb)
     let sf16 := r16.msb
     let of16 := (a16.msb != b16.msb) && (a16.msb != r16.msb)
     cf16 = a16.ult b16 ∧ (sf16 != of16) = a16.slt b16) := by
  have h8 := bv_x64_sub_and_add_flags_exact 8 (by omega) a8 b8
  have h16 := bv_x64_sub_and_add_flags_exact 16 (by omega) a16 b16
  exact ⟨
    signExtend_preserves_eq_slt_and_ult 1 64 (by omega) (by omega) a1 b1,
    signExtend_preserves_eq_slt_and_ult 8 64 (by omega) (by omega) a8 b8,
    signExtend_preserves_eq_slt_and_ult 16 64 (by omega) (by omega) a16 b16,
    ⟨h8.1, h8.2.2.2.2.1⟩,
    ⟨h16.1, h16.2.2.2.2.1⟩
  ⟩

/-!
  A-05 Stage 4a: Invariant-Guided Acyclic Cut-Point Splitting for Single-Header Natural Loops
  (`verify/leaf_mc_loop.taut`, `verify/cert/bv_loop_*.taut`, `verify/cert/mc_loop_cert_v2.taut`).

  Proves mathematically by induction on `n : Nat` that decomposing a single-header natural loop
  at its loop header cut-point `H` into 3 finite acyclic refinement segments (Segment 1 Entry->H,
  Segment 2 H->Backedge Step, Segment 3 H->Exit Return) implies bit-exact full-trace refinement
  for ALL unbounded trip counts `n = 0, 1, 2, ...` (both top-tested `-O0` loops AND loop-rotated
  bottom-tested `-O2` loops), plus `-O2` affine down-counter equivalence, fail-closed v2 loop
  verdict classification, and concrete off-by-one / step-mutation / callee-save negative controls.
-/

/-- Abstract single-header natural loop transition system parameterized over entry arguments `Arg`,
    cut-point register state `S`, memory state `M`, and return value `Ret`. -/
structure LoopSystem (Arg S M Ret : Type) where
  entryInit : Arg → M → S × M
  cond      : S → M → Bool
  step      : S → M → S × M
  exitRet   : S → M → Ret × M

/-- Exact big-step trace semantics from loop header `(s, m)` terminating after `n` loop iterations:
    returns `some (ret, m')` iff `cond` is `true` on iterations `0 .. n-1` and `false` at `n`. -/
def loopExecFrom {Arg S M Ret : Type} (sys : LoopSystem Arg S M Ret) :
    Nat → S → M → Option (Ret × M)
  | 0, s, m =>
      if sys.cond s m then none else some (sys.exitRet s m)
  | n + 1, s, m =>
      if sys.cond s m then
        let nxt := sys.step s m
        loopExecFrom sys n nxt.1 nxt.2
      else
        none

/-- Full function execution of a top-tested single-header loop for trip count `n : Nat`. -/
def loopExec {Arg S M Ret : Type} (sys : LoopSystem Arg S M Ret)
    (n : Nat) (arg : Arg) (m0 : M) : Option (Ret × M) :=
  let init := sys.entryInit arg m0
  loopExecFrom sys n init.1 init.2

/-- Segment 1 obligation (Top-Tested): entry reaches header cut-point satisfying `R` & equal memory. -/
def Seg1EntryInit {Arg KirS McS M Ret : Type}
    (kir : LoopSystem Arg KirS M Ret) (mc : LoopSystem Arg McS M Ret)
    (R : KirS → McS → Prop) : Prop :=
  ∀ arg m0,
    R (kir.entryInit arg m0).1 (mc.entryInit arg m0).1 ∧
    (kir.entryInit arg m0).2 = (mc.entryInit arg m0).2

/-- Segment 2 obligation (Top-Tested): from any related header state with `kir.cond = true`,
    machine code takes the backedge with `R`-related next state and identical post-step memory. -/
def Seg2BackedgeStep {Arg KirS McS M Ret : Type}
    (kir : LoopSystem Arg KirS M Ret) (mc : LoopSystem Arg McS M Ret)
    (R : KirS → McS → Prop) : Prop :=
  ∀ ks ms m, R ks ms → kir.cond ks m = true →
    mc.cond ms m = true ∧
    R (kir.step ks m).1 (mc.step ms m).1 ∧
    (kir.step ks m).2 = (mc.step ms m).2

/-- Segment 3 obligation (Top-Tested): from any related header state with `kir.cond = false`,
    machine code takes the exit path with bit-identical return value and post-exit memory. -/
def Seg3ExitRet {Arg KirS McS M Ret : Type}
    (kir : LoopSystem Arg KirS M Ret) (mc : LoopSystem Arg McS M Ret)
    (R : KirS → McS → Prop) : Prop :=
  ∀ ks ms m, R ks ms → kir.cond ks m = false →
    mc.cond ms m = false ∧
    mc.exitRet ms m = kir.exitRet ks m

private theorem loop_cutpoint_from_inductive {Arg KirS McS M Ret : Type}
    (kir : LoopSystem Arg KirS M Ret) (mc : LoopSystem Arg McS M Ret)
    (R : KirS → McS → Prop)
    (hSeg2 : Seg2BackedgeStep kir mc R)
    (hSeg3 : Seg3ExitRet kir mc R) :
    ∀ (n : Nat) (ks : KirS) (ms : McS) (m : M),
      R ks ms →
      loopExecFrom mc n ms m = loopExecFrom kir n ks m := by
  intro n
  induction n with
  | zero =>
    intro ks ms m hR
    unfold loopExecFrom
    cases hc : kir.cond ks m
    · have ⟨hmc, hret⟩ := hSeg3 ks ms m hR hc
      simp [hmc, hret]
    · have ⟨hmc, _, _⟩ := hSeg2 ks ms m hR hc
      simp [hmc]
  | succ k ih =>
    intro ks ms m hR
    unfold loopExecFrom
    cases hc : kir.cond ks m
    · have ⟨hmc, _⟩ := hSeg3 ks ms m hR hc
      simp [hmc]
    · have ⟨hmc, hR', hm'⟩ := hSeg2 ks ms m hR hc
      simp only [hmc, ↓reduceIte]
      rw [hm'.symm]
      exact ih (kir.step ks m).1 (mc.step ms m).1 (kir.step ks m).2 hR'

/-- Core A-05 Theorem 1 (`loop_cutpoint_bisim_inductive`):
    If `(Seg1EntryInit ∧ Seg2BackedgeStep ∧ Seg3ExitRet)` hold on cut-point state relation `R`,
    then for EVERY unbounded iteration count `n : Nat`, EVERY entry argument `arg`, and EVERY
    initial memory state `m0`, the machine-code loop terminates at the EXACT same iteration `n`
    with the EXACT same return value and post-state memory as the KIR loop. -/
theorem loop_cutpoint_bisim_inductive {Arg KirS McS M Ret : Type}
    (kir : LoopSystem Arg KirS M Ret) (mc : LoopSystem Arg McS M Ret)
    (R : KirS → McS → Prop)
    (hSeg1 : Seg1EntryInit kir mc R)
    (hSeg2 : Seg2BackedgeStep kir mc R)
    (hSeg3 : Seg3ExitRet kir mc R) :
    ∀ (n : Nat) (arg : Arg) (m0 : M),
      loopExec mc n arg m0 = loopExec kir n arg m0 := by
  intro n arg m0
  unfold loopExec
  dsimp only
  have ⟨hR0, hm0⟩ := hSeg1 arg m0
  rw [hm0.symm]
  exact loop_cutpoint_from_inductive kir mc R hSeg2 hSeg3 n
    (kir.entryInit arg m0).1 (mc.entryInit arg m0).1 (kir.entryInit arg m0).2 hR0

/-- Abstract loop-rotated (`-O2` bottom-tested `do-while`) machine-code loop system with
    pre-header zero-trip bypass (`entryBypass : Sum (Ret × M) (McS × M)`). -/
structure RotatedMcLoop (Arg McS M Ret : Type) where
  entryBypass : Arg → M → Sum (Ret × M) (McS × M)
  bodyStep    : McS → M → McS × M
  latchCont   : McS → M → Bool
  latchExit   : McS → M → Ret × M

/-- Execute `k + 1` iterations of a rotated machine loop starting at header `(ms, m)`. -/
def rotatedExecFrom {Arg McS M Ret : Type} (mc : RotatedMcLoop Arg McS M Ret) :
    Nat → McS → M → Option (Ret × M)
  | 0, ms, m =>
      let nxt := mc.bodyStep ms m
      if mc.latchCont nxt.1 nxt.2 then none else some (mc.latchExit nxt.1 nxt.2)
  | k + 1, ms, m =>
      let nxt := mc.bodyStep ms m
      if mc.latchCont nxt.1 nxt.2 then
        rotatedExecFrom mc k nxt.1 nxt.2
      else
        none

/-- Full execution of a rotated machine loop for trip count `n : Nat` (`n = 0` takes zero-trip bypass). -/
def rotatedExec {Arg McS M Ret : Type} (mc : RotatedMcLoop Arg McS M Ret)
    (n : Nat) (arg : Arg) (m0 : M) : Option (Ret × M) :=
  match n, mc.entryBypass arg m0 with
  | 0, Sum.inl retm => some retm
  | 0, Sum.inr _ => none
  | _ + 1, Sum.inl _ => none
  | k + 1, Sum.inr st => rotatedExecFrom mc k st.1 st.2

/-- Segment 1 obligation (Rotated `-O2`): zero-trip (`!cond(s0)`) bypasses header directly to exact
    KIR return; positive-trip (`cond(s0)`) enters header satisfying `R` and equal memory. -/
def RotSeg1Entry {Arg KirS McS M Ret : Type}
    (kir : LoopSystem Arg KirS M Ret) (mc : RotatedMcLoop Arg McS M Ret)
    (R : KirS → McS → Prop) : Prop :=
  ∀ arg m0,
    let init := kir.entryInit arg m0
    (kir.cond init.1 init.2 = false →
      mc.entryBypass arg m0 = Sum.inl (kir.exitRet init.1 init.2)) ∧
    (kir.cond init.1 init.2 = true →
      ∃ ms0 m1, mc.entryBypass arg m0 = Sum.inr (ms0, m1) ∧ R init.1 ms0 ∧ m1 = init.2)

/-- Segment 2 obligation (Rotated `-O2`): when BOTH `cond(ks)` and `cond(ks')` hold,
    one rotated iteration takes the backedge (`latchCont = true`) preserving `R` and memory. -/
def RotSeg2Backedge {Arg KirS McS M Ret : Type}
    (kir : LoopSystem Arg KirS M Ret) (mc : RotatedMcLoop Arg McS M Ret)
    (R : KirS → McS → Prop) : Prop :=
  ∀ ks ms m, R ks ms → kir.cond ks m = true →
    let knxt := kir.step ks m
    kir.cond knxt.1 knxt.2 = true →
    let mnxt := mc.bodyStep ms m
    mc.latchCont mnxt.1 mnxt.2 = true ∧ R knxt.1 mnxt.1 ∧ mnxt.2 = knxt.2

/-- Segment 3 obligation (Rotated `-O2`): on the final iteration (`cond(ks) = true ∧ cond(ks') = false`),
    one rotated iteration exits at the latch (`latchCont = false`) with exact KIR exit return & memory. -/
def RotSeg3LatchExit {Arg KirS McS M Ret : Type}
    (kir : LoopSystem Arg KirS M Ret) (mc : RotatedMcLoop Arg McS M Ret)
    (R : KirS → McS → Prop) : Prop :=
  ∀ ks ms m, R ks ms → kir.cond ks m = true →
    let knxt := kir.step ks m
    kir.cond knxt.1 knxt.2 = false →
    let mnxt := mc.bodyStep ms m
    mc.latchCont mnxt.1 mnxt.2 = false ∧
    mc.latchExit mnxt.1 mnxt.2 = kir.exitRet knxt.1 knxt.2

private theorem rotated_cutpoint_from_inductive {Arg KirS McS M Ret : Type}
    (kir : LoopSystem Arg KirS M Ret) (mc : RotatedMcLoop Arg McS M Ret)
    (R : KirS → McS → Prop)
    (hSeg2 : RotSeg2Backedge kir mc R)
    (hSeg3 : RotSeg3LatchExit kir mc R) :
    ∀ (k : Nat) (ks : KirS) (ms : McS) (m : M),
      R ks ms → kir.cond ks m = true →
      rotatedExecFrom mc k ms m = loopExecFrom kir (k + 1) ks m := by
  intro k
  induction k with
  | zero =>
    intro ks ms m hR hc
    unfold rotatedExecFrom loopExecFrom
    simp only [hc, ↓reduceIte]
    unfold loopExecFrom
    cases hc2 : kir.cond (kir.step ks m).1 (kir.step ks m).2
    · have ⟨hcont, hexit⟩ := hSeg3 ks ms m hR hc hc2
      simp [hcont, hexit]
    · have ⟨hcont, _, _⟩ := hSeg2 ks ms m hR hc hc2
      simp [hcont]
  | succ k' ih =>
    intro ks ms m hR hc
    unfold rotatedExecFrom loopExecFrom
    simp only [hc, ↓reduceIte]
    cases hc2 : kir.cond (kir.step ks m).1 (kir.step ks m).2
    · have ⟨hcont, _⟩ := hSeg3 ks ms m hR hc hc2
      simp only [hcont, Bool.false_eq_true, ↓reduceIte]
      unfold loopExecFrom
      simp [hc2]
    · have ⟨hcont, hR', hm'⟩ := hSeg2 ks ms m hR hc hc2
      simp only [hcont, ↓reduceIte]
      rw [hm']
      exact ih (kir.step ks m).1 (mc.bodyStep ms m).1 (kir.step ks m).2 hR' hc2

/-- Inductive bisimulation soundness for loop-rotated (`-O2` bottom-tested) machine code:
    for EVERY trip count `n : Nat` (both `n = 0` zero-trip bypass AND `n = k + 1` iterations),
    `rotatedExec mc n arg m0 = loopExec kir n arg m0`. -/
theorem loop_cutpoint_rotated_bisim_inductive {Arg KirS McS M Ret : Type}
    (kir : LoopSystem Arg KirS M Ret) (mc : RotatedMcLoop Arg McS M Ret)
    (R : KirS → McS → Prop)
    (hSeg1 : RotSeg1Entry kir mc R)
    (hSeg2 : RotSeg2Backedge kir mc R)
    (hSeg3 : RotSeg3LatchExit kir mc R) :
    ∀ (n : Nat) (arg : Arg) (m0 : M),
      rotatedExec mc n arg m0 = loopExec kir n arg m0 := by
  intro n arg m0
  have ⟨hbypass, henter⟩ := hSeg1 arg m0
  cases n with
  | zero =>
    unfold rotatedExec loopExec loopExecFrom
    dsimp only
    cases hc : kir.cond (kir.entryInit arg m0).1 (kir.entryInit arg m0).2
    · rw [hbypass hc]
      simp
    · rcases henter hc with ⟨ms0, m1, hby, _, _⟩
      rw [hby]
      simp
  | succ k =>
    unfold rotatedExec loopExec
    dsimp only
    cases hc : kir.cond (kir.entryInit arg m0).1 (kir.entryInit arg m0).2
    · rw [hbypass hc]
      unfold loopExecFrom
      simp [hc]
    · rcases henter hc with ⟨ms0, m1, hby, hR0, hm1⟩
      rw [hby, hm1]
      exact rotated_cutpoint_from_inductive kir mc R hSeg2 hSeg3 k
        (kir.entryInit arg m0).1 ms0 (kir.entryInit arg m0).2 hR0 hc

/-- Core A-05 Theorem 2 (`loop_cutpoint_zero_trip_sound`):
    Special case `n = 0` (immediate header exit for top-tested loops AND pre-header zero-trip
    bypass for rotated `-O2` loops): whenever `kir.cond(entryInit) = false`, both top-tested and
    rotated certified machine code return `some (kir.exitRet entryInit)` immediately without
    executing any loop body iteration. -/
theorem loop_cutpoint_zero_trip_sound {Arg KirS McS1 McS2 M Ret : Type}
    (kir : LoopSystem Arg KirS M Ret)
    (mcTop : LoopSystem Arg McS1 M Ret) (R1 : KirS → McS1 → Prop)
    (hT1 : Seg1EntryInit kir mcTop R1)
    (hT2 : Seg2BackedgeStep kir mcTop R1)
    (hT3 : Seg3ExitRet kir mcTop R1)
    (mcRot : RotatedMcLoop Arg McS2 M Ret) (R2 : KirS → McS2 → Prop)
    (hR1 : RotSeg1Entry kir mcRot R2)
    (hR2 : RotSeg2Backedge kir mcRot R2)
    (hR3 : RotSeg3LatchExit kir mcRot R2)
    (arg : Arg) (m0 : M)
    (hZeroTrip : kir.cond (kir.entryInit arg m0).1 (kir.entryInit arg m0).2 = false) :
    loopExec mcTop 0 arg m0 = some (kir.exitRet (kir.entryInit arg m0).1 (kir.entryInit arg m0).2) ∧
    rotatedExec mcRot 0 arg m0 = some (kir.exitRet (kir.entryInit arg m0).1 (kir.entryInit arg m0).2) := by
  have h1 := loop_cutpoint_bisim_inductive kir mcTop R1 hT1 hT2 hT3 0 arg m0
  have h2 := loop_cutpoint_rotated_bisim_inductive kir mcRot R2 hR1 hR2 hR3 0 arg m0
  have hkir : loopExec kir 0 arg m0 =
      some (kir.exitRet (kir.entryInit arg m0).1 (kir.entryInit arg m0).2) := by
    unfold loopExec loopExecFrom
    simp [hZeroTrip]
  exact ⟨h1.trans hkir, h2.trans hkir⟩

/-- `-O2` loop-reversal down-counter soundness (`CutpointExprKind.ArgSubHdr`, e.g. `shift_acc_loop`):
    For EVERY width `w ≥ 2` and ALL `i, n : BitVec w`:
    1. Modular step identity: `n - (i + 1#w) = (n - i) - 1#w`,
    2. Whenever `i <ₛ n`, `i + 1` cannot overflow signed `w` bits, so the next-iteration loop
       continuation test `(i + 1#w) <ₛ n` is bit-exact with down-counter `(n - i) - 1#w ≠ 0#w`! -/
theorem loop_downcounter_step_equiv (w : Nat) (hw : 2 ≤ w) (i n : BitVec w) :
    n - (i + 1#w) = (n - i) - 1#w ∧
    (i.slt n = true → (i + 1#w).slt n = ((n - i) - 1#w != 0#w)) := by
  have hstep : n - (i + 1#w) = (n - i) - 1#w := by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg, ← BitVec.add_assoc,
        ← BitVec.sub_eq_add_neg, ← BitVec.sub_eq_add_neg]
  refine ⟨hstep, ?_⟩
  intro hlt
  have hw1 : 1 ≤ w := by omega
  have hpow : 2 ≤ 2 ^ (w - 1) := Nat.le_self_pow (by omega) 2
  have hpow4 : 4 ≤ 2 ^ w := by
    have h2 : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
    omega
  have hi_lo : -((2 ^ (w - 1) : Nat) : Int) ≤ i.toInt := by
    have h := BitVec.le_toInt i; rw [int_pow2_eq_ofNat] at h; exact h
  have hn_lt : n.toInt < ((2 ^ (w - 1) : Nat) : Int) := by
    have h : n.toInt < (2 ^ (w - 1) : Int) := BitVec.toInt_lt; rw [int_pow2_eq_ofNat] at h; exact h
  have hilt : i.toInt < n.toInt := by
    simpa [BitVec.slt] using hlt
  have h1_toInt : (1#w).toInt = 1 := by
    rw [BitVec.toInt_eq_toNat_cond]
    have h1n : (1#w).toNat = 1 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hlt2 : 2 * 1 < 2 ^ w := by omega
    simp [h1n, hlt2]
  have hi1_toInt : (i + 1#w).toInt = i.toInt + 1 := by
    rw [BitVec.toInt_add, h1_toInt]
    exact bmod_eq_self_of_range w hw1 (i.toInt + 1) (by omega) (by omega)
  have hne_iff : ((n - i) - 1#w != 0#w) = decide (i + 1#w ≠ n) := by
    rw [← hstep]
    by_cases heq : i + 1#w = n
    · subst heq; simp
    · have hnz : n - (i + 1#w) ≠ 0#w := by
        intro h0
        apply heq
        have h1 := congrArg (· + (i + 1#w)) h0
        simpa [BitVec.sub_add_cancel] using h1.symm
      have hbt : (n - (i + 1#w) != 0#w) = true := by
        simp [bne, beq_false_of_ne hnz]
      simp [heq, hbt]
  rw [hne_iff]
  change decide ((i + 1#w).toInt < n.toInt) = decide (i + 1#w ≠ n)
  by_cases heq : i + 1#w = n
  · have hti : (i + 1#w).toInt = n.toInt := congrArg BitVec.toInt heq
    have hnot : ¬ ((i + 1#w).toInt < n.toInt) := by omega
    rw [decide_eq_false hnot, decide_eq_false (fun h => h heq)]
  · have hti_ne : (i + 1#w).toInt ≠ n.toInt := fun h => heq (BitVec.eq_of_toInt_eq h)
    have hlt' : (i + 1#w).toInt < n.toInt := by omega
    rw [decide_eq_true hlt', decide_eq_true heq]

/-- Unconditional 2-line corollary used by `bv_loop_spec.taut` Segment 3 on rotated down-counter loops:
    for ALL `w ≥ 2` and ALL `(i, n : BitVec w)`, `(i <ₛ n ∧ ¬((i + 1) <ₛ n)) → i + 1 = n`. -/
theorem loop_slt_step_exit_eq (w : Nat) (hw : 2 ≤ w) (i n : BitVec w)
    (hlt : i.slt n = true) (hge : (i + 1#w).slt n = false) :
    i + 1#w = n := by
  have ⟨hstep, heq⟩ := loop_downcounter_step_equiv w hw i n
  have h0 : ((n - i) - 1#w != 0#w) = false := by rw [← heq hlt, hge]
  have hz : n - (i + 1#w) = 0#w := by
    rw [hstep]
    simpa [bne] using h0
  have h1 := congrArg (· + (i + 1#w)) hz
  simpa [BitVec.sub_add_cancel] using h1.symm

/-- Concrete 64-bit `sum_to_n` state `(n, i, acc, calleeSaved)` for A-08 negative controls. -/
structure SumLoopState where
  n   : BitVec 64
  i   : BitVec 64
  acc : BitVec 64
  cs  : BitVec 64
  deriving DecidableEq

def sumKirSys : LoopSystem (BitVec 64 × BitVec 64) SumLoopState Unit (BitVec 64 × BitVec 64) where
  entryInit := fun (n, cs) _ => ({ n, i := 0#64, acc := 0#64, cs }, ())
  cond      := fun s _ => s.i.slt s.n
  step      := fun s _ => ({ n := s.n, i := s.i + 1#64, acc := s.acc + s.i, cs := s.cs }, ())
  exitRet   := fun s _ => ((s.acc, s.cs), ())

/-- Mutated MC 1: off-by-one loop exit condition (`<s` mutated to `<=s`!). -/
def sumMcBadCond : LoopSystem (BitVec 64 × BitVec 64) SumLoopState Unit (BitVec 64 × BitVec 64) :=
  { sumKirSys with cond := fun s _ => s.i.sle s.n }

/-- Mutated MC 2: step immediate mutated (`add 1` -> `add 2`!). -/
def sumMcBadStep : LoopSystem (BitVec 64 × BitVec 64) SumLoopState Unit (BitVec 64 × BitVec 64) :=
  { sumKirSys with step := fun s _ => ({ s with i := s.i + 2#64, acc := s.acc + s.i }, ()) }

/-- Mutated MC 3: callee-saved register clobbered inside loop body (`cs' = cs + 1`!). -/
def sumMcClobberCs : LoopSystem (BitVec 64 × BitVec 64) SumLoopState Unit (BitVec 64 × BitVec 64) :=
  { sumKirSys with step := fun s _ => ({ s with i := s.i + 1#64, acc := s.acc + s.i, cs := s.cs + 1#64 }, ()) }

/-- Mutated MC 4: pre-loop initial accumulator mutated (`mov #0` -> `mov #1`!). -/
def sumMcBadInit : LoopSystem (BitVec 64 × BitVec 64) SumLoopState Unit (BitVec 64 × BitVec 64) :=
  { sumKirSys with entryInit := fun (n, cs) _ => ({ n, i := 0#64, acc := 1#64, cs }, ()) }

/-- Core A-05 Theorem 3 (`loop_cutpoint_negative_control_off_by_one`):
    Explicitly proves ALL 4 adversarial loop mutations violate the inductive cut-point obligations
    and are rejected fail-closed:
    1. Off-by-one condition mutation (`<` -> `<=`) FAILS Segment 3 (`¬ Seg3ExitRet`),
    2. Step immediate mutation (`add 1` -> `add 2`) FAILS Segment 2 (`¬ Seg2BackedgeStep`),
    3. Callee-saved register clobber in loop body FAILS Segment 2 (`¬ Seg2BackedgeStep`),
    4. Pre-loop initial accumulator mutation (`0` -> `1`) FAILS Segment 1 (`¬ Seg1EntryInit`). -/
theorem loop_cutpoint_negative_control_off_by_one :
    ¬ Seg3ExitRet sumKirSys sumMcBadCond Eq ∧
    ¬ Seg2BackedgeStep sumKirSys sumMcBadStep Eq ∧
    ¬ Seg2BackedgeStep sumKirSys sumMcClobberCs Eq ∧
    ¬ Seg1EntryInit sumKirSys sumMcBadInit Eq := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hSeg3
    let s0 : SumLoopState := { n := 0#64, i := 0#64, acc := 0#64, cs := 0#64 }
    have h := (hSeg3 s0 s0 () rfl (by decide)).1
    have hbad : sumMcBadCond.cond s0 () = true := by decide
    rw [hbad] at h
    cases h
  · intro hSeg2
    let s0 : SumLoopState := { n := 5#64, i := 0#64, acc := 0#64, cs := 0#64 }
    have h := (hSeg2 s0 s0 () rfl (by decide)).2.1
    have hne : (sumKirSys.step s0 ()).1 ≠ (sumMcBadStep.step s0 ()).1 := by decide
    exact hne h
  · intro hSeg2
    let s0 : SumLoopState := { n := 5#64, i := 0#64, acc := 0#64, cs := 7#64 }
    have h := (hSeg2 s0 s0 () rfl (by decide)).2.1
    have hne : (sumKirSys.step s0 ()).1 ≠ (sumMcClobberCs.step s0 ()).1 := by decide
    exact hne h
  · intro hSeg1
    have h := (hSeg1 (5#64, 0#64) ()).1
    have hne : (sumKirSys.entryInit (5#64, 0#64) ()).1 ≠ (sumMcBadInit.entryInit (5#64, 0#64) ()).1 := by decide
    exact hne h

/-- Exact model of `verify/cert/mc_loop_cert_v2.taut::mc_loop_cert_v2_classify_verdict`. -/
def mcLoopCertV2ClassifyVerdict
    (schemaV2Ok sealOk objShaOk codeShaOk kirShaOk cutpointOk
     seg1SatOk seg1UnsatOk seg2SatOk seg2UnsatOk seg3SatOk seg3UnsatOk : Bool)
    : McCertV2Verdict :=
  if schemaV2Ok && sealOk && objShaOk && codeShaOk && kirShaOk && cutpointOk &&
      seg1SatOk && seg1UnsatOk && seg2SatOk && seg2UnsatOk && seg3SatOk && seg3UnsatOk
  then .refinedMachineCode
  else .unsupported

/-- Fail-closed soundness & necessity theorem for `kova-mc-cert-v2` loop cut-point replay:
    verdict is `refinedMachineCode` IFF ALL 12 independent obligations hold (schema, SHA-256 seal,
    object/code/KIR hashes, cut-point validation, and SAT+UNSAT replay of all 3 segments); failing
    ANY single obligation ALWAYS fails closed (`≠ refinedMachineCode`). -/
theorem mc_loop_cert_v2_replay_sound_and_fail_closed
    (schemaV2Ok sealOk objShaOk codeShaOk kirShaOk cutpointOk
     seg1SatOk seg1UnsatOk seg2SatOk seg2UnsatOk seg3SatOk seg3UnsatOk : Bool) :
    (mcLoopCertV2ClassifyVerdict schemaV2Ok sealOk objShaOk codeShaOk kirShaOk cutpointOk
        seg1SatOk seg1UnsatOk seg2SatOk seg2UnsatOk seg3SatOk seg3UnsatOk
        = .refinedMachineCode ↔
      schemaV2Ok = true ∧ sealOk = true ∧ objShaOk = true ∧ codeShaOk = true ∧
      kirShaOk = true ∧ cutpointOk = true ∧ seg1SatOk = true ∧ seg1UnsatOk = true ∧
      seg2SatOk = true ∧ seg2UnsatOk = true ∧ seg3SatOk = true ∧ seg3UnsatOk = true) ∧
    (cutpointOk = false →
      mcLoopCertV2ClassifyVerdict schemaV2Ok sealOk objShaOk codeShaOk kirShaOk cutpointOk
        seg1SatOk seg1UnsatOk seg2SatOk seg2UnsatOk seg3SatOk seg3UnsatOk ≠ .refinedMachineCode) ∧
    (seg1SatOk = false ∨ seg1UnsatOk = false ∨ seg2SatOk = false ∨ seg2UnsatOk = false ∨
      seg3SatOk = false ∨ seg3UnsatOk = false →
      mcLoopCertV2ClassifyVerdict schemaV2Ok sealOk objShaOk codeShaOk kirShaOk cutpointOk
        seg1SatOk seg1UnsatOk seg2SatOk seg2UnsatOk seg3SatOk seg3UnsatOk ≠ .refinedMachineCode) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold mcLoopCertV2ClassifyVerdict
    simp only [ite_eq_left_iff, Bool.and_eq_true, reduceCtorEq, imp_false, Classical.not_not, and_assoc]
  · intro hcut
    unfold mcLoopCertV2ClassifyVerdict
    simp [hcut]
  · intro hbad
    unfold mcLoopCertV2ClassifyVerdict
    rcases hbad with h | h | h | h | h | h <;> simp [h]

end LeafMcRefinement
