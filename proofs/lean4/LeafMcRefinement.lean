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

end LeafMcRefinement
