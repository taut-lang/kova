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

end LeafMcRefinement
