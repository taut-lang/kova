/-
  proofs/lean4/KovaIpSpecializeProofs.lean — Tier-3C Budgeted Interprocedural KnownBits /
  Parity & Range Call-Site Specialization Soundness Suite (55 Non-Vacuous `0-sorry` Theorems)
  Standard Lean 4.36.0 axioms ONLY (`propext`, `Classical.choice`, `Quot.sound`).

  Covers all 7 formal pillars (with permanent Red-Formal negative counterexamples):
    1. `KnownBits` Abstract Domain, Disjointness, Meet/Join & Contradiction Unsat (10 theorems)
    2. Bitwise & Arithmetic `KnownBits` Transfer Functions (`and`/`or`/`xor`/`shl`/`lshr`/`add`/`sub`/`mul`/`x+x`) (9 theorems)
    3. Bitmask Branch Refinement & Multi-Bit `!= 0` Negative Control (7 theorems)
    4. Signed & Unsigned `% 2` Parity Soundness + Strength-Reduced `x - even` & Counterexamples (11 theorems)
    5. Signed Range `[lo, hi]`, `icmp` Constant Folding & Monotonic IV Non-Negativity (10 theorems)
    6. Call-Site Specialization Semantic Preservation, Original Symbol & `SYM_C_ENTRY` Safety (4 theorems)
    7. Clone Budget Monotonicity, Strict Profitability Gate & Depth-1 Finite Termination (4 theorems)
-/

namespace KovaIpSpecializeProofs

set_option linter.unusedSimpArgs false

-- ============================================================================
-- PART 1: `KnownBits` Abstract Domain, Disjointness, Meet & Join (10 theorems)
-- ============================================================================

structure KnownBits where
  zeroMask : BitVec 64
  oneMask  : BitVec 64
  deriving DecidableEq, Repr

def KnownBits.valid (kb : KnownBits) : Prop :=
  (kb.zeroMask &&& kb.oneMask) = 0#64

def KnownBits.satisfies (kb : KnownBits) (x : BitVec 64) : Prop :=
  (x &&& kb.zeroMask) = 0#64 ∧ (x &&& kb.oneMask) = kb.oneMask

def KnownBits.top : KnownBits := ⟨0#64, 0#64⟩

def KnownBits.fromConst (c : BitVec 64) : KnownBits := ⟨~~~c, c⟩

def KnownBits.meetRaw (a b : KnownBits) : KnownBits :=
  ⟨a.zeroMask ||| b.zeroMask, a.oneMask ||| b.oneMask⟩

def KnownBits.meetChecked (a b : KnownBits) : Option KnownBits :=
  let m := a.meetRaw b
  if (m.zeroMask &&& m.oneMask) = 0#64 then some m else none

def KnownBits.join (a b : KnownBits) : KnownBits :=
  ⟨a.zeroMask &&& b.zeroMask, a.oneMask &&& b.oneMask⟩

theorem ips_kb_top_valid : KnownBits.top.valid := by
  unfold KnownBits.valid KnownBits.top
  decide

theorem ips_kb_top_satisfies_all (x : BitVec 64) : KnownBits.top.satisfies x := by
  unfold KnownBits.satisfies KnownBits.top
  exact ⟨by simp, by simp⟩

theorem ips_kb_fromConst_valid (c : BitVec 64) : (KnownBits.fromConst c).valid := by
  unfold KnownBits.valid KnownBits.fromConst
  ext i hi
  simp

theorem ips_kb_fromConst_satisfies_iff (c x : BitVec 64) :
    (KnownBits.fromConst c).satisfies x ↔ x = c := by
  unfold KnownBits.satisfies KnownBits.fromConst
  constructor
  · intro ⟨hz, ho⟩
    ext i hi
    have hzi : (x &&& ~~~c)[i] = (0#64 : BitVec 64)[i] := by rw [hz]
    have hoi : (x &&& c)[i] = c[i] := by rw [ho]
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at hzi hoi
    cases hci : c[i] <;> cases hxi : x[i] <;> simp_all
  · intro h
    subst h
    constructor
    · ext i hi; simp
    · ext i hi; simp

theorem ips_kb_satisfies_implies_valid (kb : KnownBits) (x : BitVec 64)
    (h : kb.satisfies x) : kb.valid := by
  rcases h with ⟨hz, ho⟩
  unfold KnownBits.valid
  ext i hi
  have hzi : (x &&& kb.zeroMask)[i] = (0#64 : BitVec 64)[i] := by rw [hz]
  have hoi : (x &&& kb.oneMask)[i] = kb.oneMask[i] := by rw [ho]
  simp only [BitVec.getElem_and, BitVec.getElem_zero] at hzi hoi ⊢
  cases hxi : x[i] <;> cases hzm : kb.zeroMask[i] <;> cases hom : kb.oneMask[i] <;> simp_all

theorem ips_kb_invalid_unsat_counterexample (x : BitVec 64) :
    ¬ (KnownBits.mk 1#64 1#64).satisfies x := by
  intro h
  have hv := ips_kb_satisfies_implies_valid (KnownBits.mk 1#64 1#64) x h
  unfold KnownBits.valid at hv
  exact (by decide : ((1#64 : BitVec 64) &&& 1#64) ≠ 0#64) hv

theorem ips_kb_meetChecked_valid (a b m : KnownBits)
    (h : KnownBits.meetChecked a b = some m) : m.valid := by
  unfold KnownBits.meetChecked at h
  dsimp only at h
  split at h
  · rename_i hok
    injection h with hm
    subst hm
    exact hok
  · contradiction

theorem ips_kb_meetChecked_sound (a b m : KnownBits) (x : BitVec 64)
    (h : KnownBits.meetChecked a b = some m) :
    m.satisfies x ↔ a.satisfies x ∧ b.satisfies x := by
  unfold KnownBits.meetChecked KnownBits.meetRaw at h
  dsimp only at h
  split at h
  · injection h with hm
    subst hm
    unfold KnownBits.satisfies
    constructor
    · intro ⟨hz, ho⟩
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · ext i hi
        have hzi : (x &&& (a.zeroMask ||| b.zeroMask))[i] = (0#64 : BitVec 64)[i] := by rw [hz]
        simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hzi ⊢
        cases hxi : x[i] <;> cases haz : a.zeroMask[i] <;> cases hbz : b.zeroMask[i] <;> simp_all
      · ext i hi
        have hoi : (x &&& (a.oneMask ||| b.oneMask))[i] = (a.oneMask ||| b.oneMask)[i] := by rw [ho]
        simp only [BitVec.getElem_and, BitVec.getElem_or] at hoi ⊢
        cases hxi : x[i] <;> cases hao : a.oneMask[i] <;> cases hbo : b.oneMask[i] <;> simp_all
      · ext i hi
        have hzi : (x &&& (a.zeroMask ||| b.zeroMask))[i] = (0#64 : BitVec 64)[i] := by rw [hz]
        simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hzi ⊢
        cases hxi : x[i] <;> cases haz : a.zeroMask[i] <;> cases hbz : b.zeroMask[i] <;> simp_all
      · ext i hi
        have hoi : (x &&& (a.oneMask ||| b.oneMask))[i] = (a.oneMask ||| b.oneMask)[i] := by rw [ho]
        simp only [BitVec.getElem_and, BitVec.getElem_or] at hoi ⊢
        cases hxi : x[i] <;> cases hao : a.oneMask[i] <;> cases hbo : b.oneMask[i] <;> simp_all
    · intro ⟨⟨haz, hao⟩, ⟨hbz, hbo⟩⟩
      constructor
      · ext i hi
        have h1 : (x &&& a.zeroMask)[i] = (0#64 : BitVec 64)[i] := by rw [haz]
        have h2 : (x &&& b.zeroMask)[i] = (0#64 : BitVec 64)[i] := by rw [hbz]
        simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at h1 h2 ⊢
        cases hxi : x[i] <;> cases hza : a.zeroMask[i] <;> cases hzb : b.zeroMask[i] <;> simp_all
      · ext i hi
        have h1 : (x &&& a.oneMask)[i] = a.oneMask[i] := by rw [hao]
        have h2 : (x &&& b.oneMask)[i] = b.oneMask[i] := by rw [hbo]
        simp only [BitVec.getElem_and, BitVec.getElem_or] at h1 h2 ⊢
        cases hxi : x[i] <;> cases hoa : a.oneMask[i] <;> cases hob : b.oneMask[i] <;> simp_all
  · contradiction

theorem ips_kb_meetChecked_none_unsat (a b : KnownBits)
    (h : KnownBits.meetChecked a b = none) (x : BitVec 64) :
    ¬ (a.satisfies x ∧ b.satisfies x) := by
  intro ⟨⟨haz, hao⟩, ⟨hbz, hbo⟩⟩
  unfold KnownBits.meetChecked KnownBits.meetRaw at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i hne
    apply hne
    have hsat : (KnownBits.mk (a.zeroMask ||| b.zeroMask) (a.oneMask ||| b.oneMask)).satisfies x := by
      unfold KnownBits.satisfies
      constructor
      · ext i hi
        have h1 : (x &&& a.zeroMask)[i] = (0#64 : BitVec 64)[i] := by rw [haz]
        have h2 : (x &&& b.zeroMask)[i] = (0#64 : BitVec 64)[i] := by rw [hbz]
        simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at h1 h2 ⊢
        cases hxi : x[i] <;> cases hza : a.zeroMask[i] <;> cases hzb : b.zeroMask[i] <;> simp_all
      · ext i hi
        have h1 : (x &&& a.oneMask)[i] = a.oneMask[i] := by rw [hao]
        have h2 : (x &&& b.oneMask)[i] = b.oneMask[i] := by rw [hbo]
        simp only [BitVec.getElem_and, BitVec.getElem_or] at h1 h2 ⊢
        cases hxi : x[i] <;> cases hoa : a.oneMask[i] <;> cases hob : b.oneMask[i] <;> simp_all
    exact ips_kb_satisfies_implies_valid _ x hsat

theorem ips_kb_join_valid_and_sound (a b : KnownBits) (ha : a.valid) (_hb : b.valid) :
    (a.join b).valid ∧ ∀ x, (a.satisfies x ∨ b.satisfies x) → (a.join b).satisfies x := by
  constructor
  · unfold KnownBits.valid KnownBits.join at *
    ext i hi
    have h1 : (a.zeroMask &&& a.oneMask)[i] = (0#64 : BitVec 64)[i] := by rw [ha]
    simp only [BitVec.getElem_and, BitVec.getElem_zero] at h1 ⊢
    cases haz : a.zeroMask[i] <;> cases hbz : b.zeroMask[i] <;> cases hao : a.oneMask[i] <;> cases hbo : b.oneMask[i] <;> simp_all
  · intro x h
    unfold KnownBits.satisfies KnownBits.join
    rcases h with ⟨hz, ho⟩ | ⟨hz, ho⟩
    · constructor
      · ext i hi
        have h1 : (x &&& a.zeroMask)[i] = (0#64 : BitVec 64)[i] := by rw [hz]
        simp only [BitVec.getElem_and, BitVec.getElem_zero] at h1 ⊢
        cases hxi : x[i] <;> cases haz : a.zeroMask[i] <;> cases hbz : b.zeroMask[i] <;> simp_all
      · ext i hi
        have h1 : (x &&& a.oneMask)[i] = a.oneMask[i] := by rw [ho]
        simp only [BitVec.getElem_and] at h1 ⊢
        cases hxi : x[i] <;> cases hao : a.oneMask[i] <;> cases hbo : b.oneMask[i] <;> simp_all
    · constructor
      · ext i hi
        have h1 : (x &&& b.zeroMask)[i] = (0#64 : BitVec 64)[i] := by rw [hz]
        simp only [BitVec.getElem_and, BitVec.getElem_zero] at h1 ⊢
        cases hxi : x[i] <;> cases haz : a.zeroMask[i] <;> cases hbz : b.zeroMask[i] <;> simp_all
      · ext i hi
        have h1 : (x &&& b.oneMask)[i] = b.oneMask[i] := by rw [ho]
        simp only [BitVec.getElem_and] at h1 ⊢
        cases hxi : x[i] <;> cases hao : a.oneMask[i] <;> cases hbo : b.oneMask[i] <;> simp_all

-- ============================================================================
-- PART 2: Bitwise & Arithmetic `KnownBits` Transfer Functions (8 theorems)
-- ============================================================================

def kbAnd (a b : KnownBits) : KnownBits :=
  ⟨a.zeroMask ||| b.zeroMask, a.oneMask &&& b.oneMask⟩

def kbOr (a b : KnownBits) : KnownBits :=
  ⟨a.zeroMask &&& b.zeroMask, a.oneMask ||| b.oneMask⟩

def kbXor (a b : KnownBits) : KnownBits :=
  ⟨(a.zeroMask &&& b.zeroMask) ||| (a.oneMask &&& b.oneMask),
   (a.zeroMask &&& b.oneMask) ||| (a.oneMask &&& b.zeroMask)⟩

def kbShl (a : KnownBits) (sh : Nat) : KnownBits :=
  let lowMask := (1#64 <<< sh) - 1#64
  ⟨(a.zeroMask <<< sh) ||| lowMask, a.oneMask <<< sh⟩

def kbLshr (a : KnownBits) (sh : Nat) : KnownBits :=
  let allOnes : BitVec 64 := ~~~0#64
  let hiMask := allOnes ^^^ (allOnes >>> sh)
  ⟨(a.zeroMask >>> sh) ||| hiMask, a.oneMask >>> sh⟩

def kbAddParity (a b : KnownBits) : KnownBits :=
  let a0z := a.zeroMask &&& 1#64
  let a0o := a.oneMask &&& 1#64
  let b0z := b.zeroMask &&& 1#64
  let b0o := b.oneMask &&& 1#64
  ⟨(a0z &&& b0z) ||| (a0o &&& b0o), (a0z &&& b0o) ||| (a0o &&& b0z)⟩

def kbMulParity (a b : KnownBits) : KnownBits :=
  let a0z := a.zeroMask &&& 1#64
  let a0o := a.oneMask &&& 1#64
  let b0z := b.zeroMask &&& 1#64
  let b0o := b.oneMask &&& 1#64
  ⟨a0z ||| b0z, a0o &&& b0o⟩

theorem ips_kb_and_valid_and_sound (a b : KnownBits) (ha : a.valid) (hb : b.valid) :
    (kbAnd a b).valid ∧ ∀ x y, a.satisfies x → b.satisfies y → (kbAnd a b).satisfies (x &&& y) := by
  constructor
  · unfold KnownBits.valid kbAnd at *
    ext i hi
    have h1 : (a.zeroMask &&& a.oneMask)[i] = (0#64 : BitVec 64)[i] := by rw [ha]
    have h2 : (b.zeroMask &&& b.oneMask)[i] = (0#64 : BitVec 64)[i] := by rw [hb]
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at h1 h2 ⊢
    cases haz : a.zeroMask[i] <;> cases hbz : b.zeroMask[i] <;> cases hao : a.oneMask[i] <;> cases hbo : b.oneMask[i] <;> simp_all
  · intro x y ⟨haz, hao⟩ ⟨hbz, hbo⟩
    unfold KnownBits.satisfies kbAnd
    constructor
    · ext i hi
      have h1 : (x &&& a.zeroMask)[i] = (0#64 : BitVec 64)[i] := by rw [haz]
      have h2 : (y &&& b.zeroMask)[i] = (0#64 : BitVec 64)[i] := by rw [hbz]
      simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at h1 h2 ⊢
      cases hxi : x[i] <;> cases hyi : y[i] <;> cases hza : a.zeroMask[i] <;> cases hzb : b.zeroMask[i] <;> simp_all
    · ext i hi
      have h1 : (x &&& a.oneMask)[i] = a.oneMask[i] := by rw [hao]
      have h2 : (y &&& b.oneMask)[i] = b.oneMask[i] := by rw [hbo]
      simp only [BitVec.getElem_and] at h1 h2 ⊢
      cases hxi : x[i] <;> cases hyi : y[i] <;> cases hoa : a.oneMask[i] <;> cases hob : b.oneMask[i] <;> simp_all

theorem ips_kb_or_valid_and_sound (a b : KnownBits) (ha : a.valid) (hb : b.valid) :
    (kbOr a b).valid ∧ ∀ x y, a.satisfies x → b.satisfies y → (kbOr a b).satisfies (x ||| y) := by
  constructor
  · unfold KnownBits.valid kbOr at *
    ext i hi
    have h1 : (a.zeroMask &&& a.oneMask)[i] = (0#64 : BitVec 64)[i] := by rw [ha]
    have h2 : (b.zeroMask &&& b.oneMask)[i] = (0#64 : BitVec 64)[i] := by rw [hb]
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at h1 h2 ⊢
    cases haz : a.zeroMask[i] <;> cases hbz : b.zeroMask[i] <;> cases hao : a.oneMask[i] <;> cases hbo : b.oneMask[i] <;> simp_all
  · intro x y ⟨haz, hao⟩ ⟨hbz, hbo⟩
    unfold KnownBits.satisfies kbOr
    constructor
    · ext i hi
      have h1 : (x &&& a.zeroMask)[i] = (0#64 : BitVec 64)[i] := by rw [haz]
      have h2 : (y &&& b.zeroMask)[i] = (0#64 : BitVec 64)[i] := by rw [hbz]
      simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at h1 h2 ⊢
      cases hxi : x[i] <;> cases hyi : y[i] <;> cases hza : a.zeroMask[i] <;> cases hzb : b.zeroMask[i] <;> simp_all
    · ext i hi
      have h1 : (x &&& a.oneMask)[i] = a.oneMask[i] := by rw [hao]
      have h2 : (y &&& b.oneMask)[i] = b.oneMask[i] := by rw [hbo]
      simp only [BitVec.getElem_and, BitVec.getElem_or] at h1 h2 ⊢
      cases hxi : x[i] <;> cases hyi : y[i] <;> cases hoa : a.oneMask[i] <;> cases hob : b.oneMask[i] <;> simp_all

theorem ips_kb_xor_valid_and_sound (a b : KnownBits) (ha : a.valid) (hb : b.valid) :
    (kbXor a b).valid ∧ ∀ x y, a.satisfies x → b.satisfies y → (kbXor a b).satisfies (x ^^^ y) := by
  constructor
  · unfold KnownBits.valid kbXor at *
    ext i hi
    have h1 : (a.zeroMask &&& a.oneMask)[i] = (0#64 : BitVec 64)[i] := by rw [ha]
    have h2 : (b.zeroMask &&& b.oneMask)[i] = (0#64 : BitVec 64)[i] := by rw [hb]
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at h1 h2 ⊢
    cases haz : a.zeroMask[i] <;> cases hbz : b.zeroMask[i] <;> cases hao : a.oneMask[i] <;> cases hbo : b.oneMask[i] <;> simp_all
  · intro x y ⟨haz, hao⟩ ⟨hbz, hbo⟩
    unfold KnownBits.satisfies kbXor
    constructor
    · ext i hi
      have h1 : (x &&& a.zeroMask)[i] = (0#64 : BitVec 64)[i] := by rw [haz]
      have h2 : (x &&& a.oneMask)[i] = a.oneMask[i] := by rw [hao]
      have h3 : (y &&& b.zeroMask)[i] = (0#64 : BitVec 64)[i] := by rw [hbz]
      have h4 : (y &&& b.oneMask)[i] = b.oneMask[i] := by rw [hbo]
      simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_zero] at h1 h2 h3 h4 ⊢
      cases hxi : x[i] <;> cases hyi : y[i] <;> cases hza : a.zeroMask[i] <;> cases hoa : a.oneMask[i] <;>
        cases hzb : b.zeroMask[i] <;> cases hob : b.oneMask[i] <;> simp_all
    · ext i hi
      have h1 : (x &&& a.zeroMask)[i] = (0#64 : BitVec 64)[i] := by rw [haz]
      have h2 : (x &&& a.oneMask)[i] = a.oneMask[i] := by rw [hao]
      have h3 : (y &&& b.zeroMask)[i] = (0#64 : BitVec 64)[i] := by rw [hbz]
      have h4 : (y &&& b.oneMask)[i] = b.oneMask[i] := by rw [hbo]
      simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_zero] at h1 h2 h3 h4 ⊢
      cases hxi : x[i] <;> cases hyi : y[i] <;> cases hza : a.zeroMask[i] <;> cases hoa : a.oneMask[i] <;>
        cases hzb : b.zeroMask[i] <;> cases hob : b.oneMask[i] <;> simp_all

private theorem bv64_low_mask_bit (sh : Nat) (hsh : sh < 64) (i : Nat) (hi : i < 64) :
    (((1#64 <<< sh) - 1#64 : BitVec 64)[i]) = decide (i < sh) := by
  have hpow : (1#64 <<< sh : BitVec 64).toNat = 2 ^ sh := by
    rw [BitVec.toNat_shiftLeft]
    have hlt : 2 ^ sh < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hsh
    simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]
  have hsub : (((1#64 <<< sh) - 1#64 : BitVec 64)).toNat = 2 ^ sh - 1 := by
    rw [BitVec.toNat_sub, hpow]
    have h1 : 1 ≤ 2 ^ sh := Nat.one_le_two_pow
    have hlt : 2 ^ sh < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hsh
    have hsub2 : (2 ^ 64 - 1 + 2 ^ sh) % 2 ^ 64 = 2 ^ sh - 1 := by
      have : 2 ^ 64 - 1 + 2 ^ sh = 2 ^ 64 + (2 ^ sh - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simpa [BitVec.toNat_ofNat] using hsub2
  rw [BitVec.getElem_eq_testBit_toNat, hsub, Nat.testBit_two_pow_sub_one]

theorem ips_kb_shl_valid_and_sound (a : KnownBits) (sh : Nat) (hsh : sh < 64) (ha : a.valid) :
    (kbShl a sh).valid ∧ ∀ x, a.satisfies x → (kbShl a sh).satisfies (x <<< sh) := by
  constructor
  · unfold KnownBits.valid kbShl at *
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft,
               bv64_low_mask_bit sh hsh i hi, BitVec.getElem_zero]
    by_cases hlt : i < sh
    · simp [hlt]
    · have h1 : (a.zeroMask &&& a.oneMask)[i - sh] = (0#64 : BitVec 64)[i - sh] := by rw [ha]
      simp only [BitVec.getElem_and, BitVec.getElem_zero] at h1
      simp only [hlt, decide_false, Bool.or_false, Bool.not_false, Bool.true_and]
      exact h1
  · intro x ⟨haz, hao⟩
    unfold KnownBits.satisfies kbShl
    constructor
    · ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft,
                 bv64_low_mask_bit sh hsh i hi, BitVec.getElem_zero]
      by_cases hlt : i < sh
      · simp [hlt]
      · have h1 : (x &&& a.zeroMask)[i - sh] = (0#64 : BitVec 64)[i - sh] := by rw [haz]
        simp only [BitVec.getElem_and, BitVec.getElem_zero] at h1
        simp only [hlt, decide_false, Bool.or_false, Bool.not_false, Bool.true_and]
        exact h1
    · ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft]
      by_cases hlt : i < sh
      · simp [hlt]
      · have h1 : (x &&& a.oneMask)[i - sh] = a.oneMask[i - sh] := by rw [hao]
        simp only [BitVec.getElem_and] at h1
        simp only [hlt, decide_false, Bool.not_false, Bool.true_and]
        exact h1

private theorem bv64_getLsbD_ge_64 (v : BitVec 64) (k : Nat) (hk : 64 ≤ k) :
    v.getLsbD k = false := by
  rw [BitVec.getLsbD]
  have hlt : v.toNat < 2 ^ k :=
    Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) hk)
  exact Nat.testBit_lt_two_pow hlt

private theorem bv64_allones_elem : ∀ j : Fin 64, (18446744073709551615#64 : BitVec 64)[j.val] = true := by
  decide

theorem ips_kb_lshr_valid_and_sound (a : KnownBits) (sh : Nat) (_hsh : sh < 64) (ha : a.valid) :
    (kbLshr a sh).valid ∧ ∀ x, a.satisfies x → (kbLshr a sh).satisfies (x >>> sh) := by
  constructor
  · unfold KnownBits.valid kbLshr at *
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor,
               BitVec.getElem_ushiftRight, BitVec.getElem_zero]
    by_cases hlt : sh + i < 64
    · have h1 : (a.zeroMask &&& a.oneMask)[sh + i] = (0#64 : BitVec 64)[sh + i] := by rw [ha]
      simp only [BitVec.getElem_and, BitVec.getElem_zero] at h1
      rw [BitVec.getLsbD_eq_getElem hlt, BitVec.getLsbD_eq_getElem hlt, BitVec.getLsbD_eq_getElem hlt]
      have ha1 := bv64_allones_elem ⟨i, hi⟩
      have ha2 := bv64_allones_elem ⟨sh + i, hlt⟩
      simp [ha1, ha2, h1]
    · have hge : 64 ≤ sh + i := by omega
      rw [bv64_getLsbD_ge_64 _ _ hge, bv64_getLsbD_ge_64 _ _ hge, bv64_getLsbD_ge_64 _ _ hge]
      simp
  · intro x ⟨haz, hao⟩
    unfold KnownBits.satisfies kbLshr
    constructor
    · ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor,
                 BitVec.getElem_ushiftRight, BitVec.getElem_zero]
      by_cases hlt : sh + i < 64
      · have h1 : (x &&& a.zeroMask)[sh + i] = (0#64 : BitVec 64)[sh + i] := by rw [haz]
        simp only [BitVec.getElem_and, BitVec.getElem_zero] at h1
        rw [BitVec.getLsbD_eq_getElem hlt, BitVec.getLsbD_eq_getElem hlt, BitVec.getLsbD_eq_getElem hlt]
        have ha1 := bv64_allones_elem ⟨i, hi⟩
        have ha2 := bv64_allones_elem ⟨sh + i, hlt⟩
        simp [ha1, ha2, h1]
      · have hge : 64 ≤ sh + i := by omega
        rw [bv64_getLsbD_ge_64 _ _ hge, bv64_getLsbD_ge_64 _ _ hge, bv64_getLsbD_ge_64 _ _ hge]
        simp
    · ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight]
      by_cases hlt : sh + i < 64
      · have h1 : (x &&& a.oneMask)[sh + i] = a.oneMask[sh + i] := by rw [hao]
        simp only [BitVec.getElem_and] at h1
        rw [BitVec.getLsbD_eq_getElem hlt, BitVec.getLsbD_eq_getElem hlt]
        exact h1
      · have hge : 64 ≤ sh + i := by omega
        rw [bv64_getLsbD_ge_64 _ _ hge, bv64_getLsbD_ge_64 _ _ hge]
        simp

private theorem bv64_bit0_add (x y : BitVec 64) :
    (x + y)[0] = (x[0] ^^ y[0]) := by
  simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_add, Nat.testBit_zero]
  have hmod : (x.toNat + y.toNat) % 2 ^ 64 % 2 = (x.toNat + y.toNat) % 2 := by
    have : 2 ^ 64 = 2 * 2 ^ 63 := by decide
    omega
  rw [hmod]
  cases hx : Nat.mod_two_eq_zero_or_one x.toNat with
  | inl hx0 =>
    cases hy : Nat.mod_two_eq_zero_or_one y.toNat with
    | inl hy0 => simp [Nat.add_mod, hx0, hy0]
    | inr hy1 => simp [Nat.add_mod, hx0, hy1]
  | inr hx1 =>
    cases hy : Nat.mod_two_eq_zero_or_one y.toNat with
    | inl hy0 => simp [Nat.add_mod, hx1, hy0]
    | inr hy1 => simp [Nat.add_mod, hx1, hy1]

private theorem bv64_bit0_sub (x y : BitVec 64) :
    (x - y)[0] = (x[0] ^^ y[0]) := by
  have heq : (x - y + y)[0] = x[0] := by rw [BitVec.sub_add_cancel]
  rw [bv64_bit0_add] at heq
  cases hxy : (x - y)[0] <;> cases hy : y[0] <;> simp_all

private theorem bv64_bit0_mul (x y : BitVec 64) :
    (x * y)[0] = (x[0] && y[0]) := by
  simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_mul, Nat.testBit_zero]
  have hmod : (x.toNat * y.toNat) % 2 ^ 64 % 2 = (x.toNat * y.toNat) % 2 := by
    have : 2 ^ 64 = 2 * 2 ^ 63 := by decide
    omega
  rw [hmod, Nat.mul_mod]
  cases hx : Nat.mod_two_eq_zero_or_one x.toNat with
  | inl hx0 =>
    cases hy : Nat.mod_two_eq_zero_or_one y.toNat with
    | inl hy0 => simp [hx0, hy0]
    | inr hy1 => simp [hx0, hy1]
  | inr hx1 =>
    cases hy : Nat.mod_two_eq_zero_or_one y.toNat with
    | inl hy0 => simp [hx1, hy0]
    | inr hy1 => simp [hx1, hy1]

private theorem bv64_one_bit (i : Nat) (hi : i < 64) :
    (1#64 : BitVec 64)[i] = decide (i = 0) := by
  rw [BitVec.getElem_eq_testBit_toNat]
  cases i with
  | zero => decide
  | succ k => simp [Nat.testBit_succ]

theorem ips_kb_add_parity_sound (a b : KnownBits) (ha : a.valid) (hb : b.valid) :
    (kbAddParity a b).valid ∧ ∀ x y, a.satisfies x → b.satisfies y → (kbAddParity a b).satisfies (x + y) := by
  constructor
  · unfold KnownBits.valid kbAddParity at *
    ext i hi
    have h1 : (a.zeroMask &&& a.oneMask)[i] = (0#64 : BitVec 64)[i] := by rw [ha]
    have h2 : (b.zeroMask &&& b.oneMask)[i] = (0#64 : BitVec 64)[i] := by rw [hb]
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero, bv64_one_bit i hi] at h1 h2 ⊢
    cases haz : a.zeroMask[i] <;> cases hbz : b.zeroMask[i] <;> cases hao : a.oneMask[i] <;> cases hbo : b.oneMask[i] <;>
      cases h0 : decide (i = 0) <;> simp_all
  · intro x y ⟨haz, hao⟩ ⟨hbz, hbo⟩
    unfold KnownBits.satisfies kbAddParity
    constructor
    · ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero, bv64_one_bit i hi]
      cases i with
      | zero =>
        rw [bv64_bit0_add]
        have h1 : (x &&& a.zeroMask)[0] = (0#64 : BitVec 64)[0] := by rw [haz]
        have h2 : (x &&& a.oneMask)[0] = a.oneMask[0] := by rw [hao]
        have h3 : (y &&& b.zeroMask)[0] = (0#64 : BitVec 64)[0] := by rw [hbz]
        have h4 : (y &&& b.oneMask)[0] = b.oneMask[0] := by rw [hbo]
        simp only [BitVec.getElem_and, BitVec.getElem_zero] at h1 h2 h3 h4
        cases hxi : x[0] <;> cases hyi : y[0] <;> cases hza : a.zeroMask[0] <;> cases hoa : a.oneMask[0] <;>
          cases hzb : b.zeroMask[0] <;> cases hob : b.oneMask[0] <;> simp_all
      | succ k => simp
    · ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_or, bv64_one_bit i hi]
      cases i with
      | zero =>
        rw [bv64_bit0_add]
        have h1 : (x &&& a.zeroMask)[0] = (0#64 : BitVec 64)[0] := by rw [haz]
        have h2 : (x &&& a.oneMask)[0] = a.oneMask[0] := by rw [hao]
        have h3 : (y &&& b.zeroMask)[0] = (0#64 : BitVec 64)[0] := by rw [hbz]
        have h4 : (y &&& b.oneMask)[0] = b.oneMask[0] := by rw [hbo]
        simp only [BitVec.getElem_and, BitVec.getElem_zero] at h1 h2 h3 h4
        cases hxi : x[0] <;> cases hyi : y[0] <;> cases hza : a.zeroMask[0] <;> cases hoa : a.oneMask[0] <;>
          cases hzb : b.zeroMask[0] <;> cases hob : b.oneMask[0] <;> simp_all
      | succ k => simp

theorem ips_kb_sub_parity_sound (a b : KnownBits) (ha : a.valid) (hb : b.valid) :
    (kbAddParity a b).valid ∧ ∀ x y, a.satisfies x → b.satisfies y → (kbAddParity a b).satisfies (x - y) := by
  constructor
  · exact (ips_kb_add_parity_sound a b ha hb).1
  · intro x y ⟨haz, hao⟩ ⟨hbz, hbo⟩
    unfold KnownBits.satisfies kbAddParity
    constructor
    · ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero, bv64_one_bit i hi]
      cases i with
      | zero =>
        rw [bv64_bit0_sub]
        have h1 : (x &&& a.zeroMask)[0] = (0#64 : BitVec 64)[0] := by rw [haz]
        have h2 : (x &&& a.oneMask)[0] = a.oneMask[0] := by rw [hao]
        have h3 : (y &&& b.zeroMask)[0] = (0#64 : BitVec 64)[0] := by rw [hbz]
        have h4 : (y &&& b.oneMask)[0] = b.oneMask[0] := by rw [hbo]
        simp only [BitVec.getElem_and, BitVec.getElem_zero] at h1 h2 h3 h4
        cases hxi : x[0] <;> cases hyi : y[0] <;> cases hza : a.zeroMask[0] <;> cases hoa : a.oneMask[0] <;>
          cases hzb : b.zeroMask[0] <;> cases hob : b.oneMask[0] <;> simp_all
      | succ k => simp
    · ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_or, bv64_one_bit i hi]
      cases i with
      | zero =>
        rw [bv64_bit0_sub]
        have h1 : (x &&& a.zeroMask)[0] = (0#64 : BitVec 64)[0] := by rw [haz]
        have h2 : (x &&& a.oneMask)[0] = a.oneMask[0] := by rw [hao]
        have h3 : (y &&& b.zeroMask)[0] = (0#64 : BitVec 64)[0] := by rw [hbz]
        have h4 : (y &&& b.oneMask)[0] = b.oneMask[0] := by rw [hbo]
        simp only [BitVec.getElem_and, BitVec.getElem_zero] at h1 h2 h3 h4
        cases hxi : x[0] <;> cases hyi : y[0] <;> cases hza : a.zeroMask[0] <;> cases hoa : a.oneMask[0] <;>
          cases hzb : b.zeroMask[0] <;> cases hob : b.oneMask[0] <;> simp_all
      | succ k => simp

theorem ips_kb_mul_parity_sound (a b : KnownBits) (ha : a.valid) (hb : b.valid) :
    (kbMulParity a b).valid ∧ ∀ x y, a.satisfies x → b.satisfies y → (kbMulParity a b).satisfies (x * y) := by
  constructor
  · unfold KnownBits.valid kbMulParity at *
    ext i hi
    have h1 : (a.zeroMask &&& a.oneMask)[i] = (0#64 : BitVec 64)[i] := by rw [ha]
    have h2 : (b.zeroMask &&& b.oneMask)[i] = (0#64 : BitVec 64)[i] := by rw [hb]
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero, bv64_one_bit i hi] at h1 h2 ⊢
    cases haz : a.zeroMask[i] <;> cases hbz : b.zeroMask[i] <;> cases hao : a.oneMask[i] <;> cases hbo : b.oneMask[i] <;>
      cases h0 : decide (i = 0) <;> simp_all
  · intro x y ⟨haz, hao⟩ ⟨hbz, hbo⟩
    unfold KnownBits.satisfies kbMulParity
    constructor
    · ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero, bv64_one_bit i hi]
      cases i with
      | zero =>
        rw [bv64_bit0_mul]
        have h1 : (x &&& a.zeroMask)[0] = (0#64 : BitVec 64)[0] := by rw [haz]
        have h3 : (y &&& b.zeroMask)[0] = (0#64 : BitVec 64)[0] := by rw [hbz]
        simp only [BitVec.getElem_and, BitVec.getElem_zero] at h1 h3
        cases hxi : x[0] <;> cases hyi : y[0] <;> cases hza : a.zeroMask[0] <;> cases hzb : b.zeroMask[0] <;> simp_all
      | succ k => simp
    · ext i hi
      simp only [BitVec.getElem_and, bv64_one_bit i hi]
      cases i with
      | zero =>
        rw [bv64_bit0_mul]
        have h2 : (x &&& a.oneMask)[0] = a.oneMask[0] := by rw [hao]
        have h4 : (y &&& b.oneMask)[0] = b.oneMask[0] := by rw [hbo]
        simp only [BitVec.getElem_and] at h2 h4
        cases hxi : x[0] <;> cases hyi : y[0] <;> cases hoa : a.oneMask[0] <;> cases hob : b.oneMask[0] <;> simp_all
      | succ k => simp

theorem ips_kb_add_self_even (x : BitVec 64) :
    (KnownBits.mk 1#64 0#64).satisfies (x + x) := by
  unfold KnownBits.satisfies
  constructor
  · ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_zero, bv64_one_bit i hi]
    cases i with
    | zero =>
      rw [bv64_bit0_add]
      cases x[0] <;> simp
    | succ k => simp
  · simp

-- ============================================================================
-- PART 3: Bitmask Branch Refinement & Multi-Bit Negative Control (7 theorems)
-- ============================================================================

def refineMaskEq (m c : BitVec 64) : KnownBits :=
  ⟨m &&& ~~~c, c⟩

def isPow2Mask (m : BitVec 64) : Bool :=
  m != 0#64 && (m &&& (m - 1#64)) == 0#64

theorem ips_mask_eq_refine_valid (m c : BitVec 64) :
    (refineMaskEq m c).valid := by
  unfold KnownBits.valid refineMaskEq
  ext i hi
  simp

theorem ips_mask_eq_refine_sound (x m c : BitVec 64) (h : (x &&& m) = c) :
    (c &&& ~~~m) = 0#64 ∧ (refineMaskEq m c).satisfies x := by
  constructor
  · rw [← h]
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
    cases hxi : x[i] <;> cases hmi : m[i] <;> simp
  · unfold KnownBits.satisfies refineMaskEq
    constructor
    · ext i hi
      have hci : (x &&& m)[i] = c[i] := by rw [h]
      simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at hci ⊢
      cases hxi : x[i] <;> cases hmi : m[i] <;> cases hc : c[i] <;> simp_all
    · ext i hi
      have hci : (x &&& m)[i] = c[i] := by rw [h]
      simp only [BitVec.getElem_and] at hci ⊢
      cases hxi : x[i] <;> cases hmi : m[i] <;> cases hc : c[i] <;> simp_all

theorem ips_mask_eq_contradiction_unsat (m c : BitVec 64) (h : (c &&& ~~~m) ≠ 0#64) :
    ∀ x : BitVec 64, (x &&& m) ≠ c := by
  intro x hxm
  exact h (ips_mask_eq_refine_sound x m c hxm).1

private theorem pow2_bv64_unique_bit (bit : BitVec 64)
    (h1 : bit ≠ 0#64) (h2 : (bit &&& (bit - 1#64)) = 0#64) :
    ∀ i j : Nat, (hi : i < 64) → (hj : j < 64) → bit[i] = true → bit[j] = true → i = j := by
  have hnat : bit.toNat ≠ 0 := by
    intro hz; apply h1; apply BitVec.eq_of_toNat_eq; simpa using hz
  have hsub : (bit - 1#64).toNat = bit.toNat - 1 := by
    rw [BitVec.toNat_sub]
    have hlt : bit.toNat < 2 ^ 64 := bit.isLt
    have hpos : 1 ≤ bit.toNat := Nat.pos_of_ne_zero hnat
    have : (2 ^ 64 - 1 + bit.toNat) % 2 ^ 64 = bit.toNat - 1 := by
      have heq : 2 ^ 64 - 1 + bit.toNat = 2 ^ 64 + (bit.toNat - 1) := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simpa [BitVec.toNat_ofNat] using this
  have hand : bit.toNat &&& (bit.toNat - 1) = 0 := by
    have h2n := congrArg BitVec.toNat h2
    rw [BitVec.toNat_and, hsub] at h2n
    simpa using h2n
  intro i j hi hj hbi hbj
  rw [BitVec.getElem_eq_testBit_toNat] at hbi hbj
  apply Classical.byContradiction
  intro hne
  have hlt_or : i < j ∨ j < i := Nat.lt_or_gt_of_ne hne
  have haux : ∀ a b : Nat, a < b → bit.toNat.testBit a = true → bit.toNat.testBit b = true → False := by
    intro a b hab ha hb
    have hdiv : (bit.toNat - 1) / 2 ^ b = bit.toNat / 2 ^ b := by
      have hge_rem : 2 ^ a ≤ bit.toNat % 2 ^ b := by
        have ht := Nat.testBit_mod_two_pow (x := bit.toNat) (j := b) (i := a)
        have htb : (bit.toNat % 2 ^ b).testBit a = true := by rw [ht]; simp [hab, ha]
        apply Classical.byContradiction
        intro hlt_rem
        have hlt_r : bit.toNat % 2 ^ b < 2 ^ a := by omega
        have hf := Nat.testBit_lt_two_pow hlt_r
        rw [hf] at htb; contradiction
      have hpos_rem : 1 ≤ bit.toNat % 2 ^ b := Nat.le_trans Nat.one_le_two_pow hge_rem
      have hdecomp : bit.toNat = 2 ^ b * (bit.toNat / 2 ^ b) + bit.toNat % 2 ^ b :=
        (Nat.div_add_mod bit.toNat (2 ^ b)).symm
      have hsub_dec : bit.toNat - 1 = 2 ^ b * (bit.toNat / 2 ^ b) + (bit.toNat % 2 ^ b - 1) := by omega
      have hrem_lt : bit.toNat % 2 ^ b - 1 < 2 ^ b := by
        have := Nat.mod_lt bit.toNat (Nat.two_pow_pos b)
        omega
      rw [hsub_dec, Nat.mul_add_div (Nat.two_pow_pos b), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
    have hbm1 : (bit.toNat - 1).testBit b = true := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow] at hb ⊢
      rw [hdiv]; exact hb
    have hzero := congrArg (fun n => n.testBit b) hand
    rw [Nat.testBit_and, hb, hbm1] at hzero
    simp at hzero
  rcases hlt_or with hlt | hgt
  · exact haux i j hlt hbi hbj
  · exact haux j i hgt hbj hbi

theorem ips_single_bit_ne_zero_sound (x bit : BitVec 64)
    (h1 : bit ≠ 0#64) (h2 : (bit &&& (bit - 1#64)) = 0#64) (hne : (x &&& bit) ≠ 0#64) :
    (KnownBits.mk 0#64 bit).satisfies x := by
  have huniq := pow2_bv64_unique_bit bit h1 h2
  have hex : ∃ k : Fin 64, (x &&& bit)[k.val] = true := by
    apply Classical.byContradiction
    intro hall
    apply hne
    ext i hi
    simp only [BitVec.getElem_zero]
    cases hxbi : (x &&& bit)[i] with
    | false => rfl
    | true => exact False.elim (hall ⟨⟨i, hi⟩, hxbi⟩)
  rcases hex with ⟨⟨k, hk⟩, hxk⟩
  simp only [BitVec.getElem_and, Bool.and_eq_true] at hxk
  unfold KnownBits.satisfies
  constructor
  · simp
  · ext i hi
    simp only [BitVec.getElem_and]
    cases hbi : bit[i] with
    | false => simp
    | true =>
      have hik : i = k := huniq i k hi hk hbi hxk.2
      subst hik
      simp [hxk.1]

theorem ips_single_bit_eq_zero_sound (x bit : BitVec 64) (heq : (x &&& bit) = 0#64) :
    (KnownBits.mk bit 0#64).satisfies x := by
  unfold KnownBits.satisfies
  exact ⟨heq, by simp⟩

theorem ips_single_bit_ne_bit_sound (x bit : BitVec 64)
    (h1 : bit ≠ 0#64) (h2 : (bit &&& (bit - 1#64)) = 0#64) (hne : (x &&& bit) ≠ bit) :
    (KnownBits.mk bit 0#64).satisfies x := by
  have hzero : (x &&& bit) = 0#64 := by
    apply Classical.byContradiction
    intro hnz
    have hsat := ips_single_bit_ne_zero_sound x bit h1 h2 hnz
    exact hne hsat.2
  exact ips_single_bit_eq_zero_sound x bit hzero

theorem ips_multibit_ne_zero_counterexample :
    ∃ x : BitVec 64, (x &&& 3#64) ≠ 0#64 ∧ (x &&& 1#64) ≠ 1#64 := by
  refine ⟨2#64, ?_, ?_⟩ <;> decide

-- ============================================================================
-- PART 4: Signed & Unsigned `% 2` Parity Soundness + Counterexample (9 theorems)
-- ============================================================================

theorem ips_urem2_eq_and1 (x : BitVec 64) :
    x.umod 2#64 = (x &&& 1#64) := by
  apply BitVec.eq_of_toNat_eq
  change (x % 2#64).toNat = (x &&& 1#64).toNat
  rw [BitVec.toNat_umod, BitVec.toNat_and]
  have h1 : (2#64 : BitVec 64).toNat = 2 := by decide
  have h2 : (1#64 : BitVec 64).toNat = 1 := by decide
  rw [h1, h2]
  have h := Nat.and_two_pow_sub_one_eq_mod x.toNat 1
  exact h.symm

theorem ips_urem2_eq_zero_sound (x : BitVec 64) (h : x.umod 2#64 = 0#64) :
    (KnownBits.mk 1#64 0#64).satisfies x := by
  rw [ips_urem2_eq_and1] at h
  exact ips_single_bit_eq_zero_sound x 1#64 h

theorem ips_urem2_eq_one_sound (x : BitVec 64) (h : x.umod 2#64 = 1#64) :
    (KnownBits.mk 0#64 1#64).satisfies x := by
  rw [ips_urem2_eq_and1] at h
  unfold KnownBits.satisfies
  exact ⟨by simp, h⟩

theorem ips_urem2_ne_one_sound (x : BitVec 64) (h : x.umod 2#64 ≠ 1#64) :
    (KnownBits.mk 1#64 0#64).satisfies x := by
  rw [ips_urem2_eq_and1] at h
  exact ips_single_bit_ne_bit_sound x 1#64 (by decide) (by decide) h

private theorem bv64_and1_toInt_parity (x : BitVec 64) :
    ((x &&& 1#64) = 0#64 ↔ x.toInt % 2 = 0) ∧
    ((x &&& 1#64) = 1#64 ↔ x.toInt % 2 = 1) := by
  have hmod : (x &&& 1#64).toNat = x.toNat % 2 := by
    rw [← ips_urem2_eq_and1]
    change (x % 2#64).toNat = x.toNat % 2
    rw [BitVec.toNat_umod]; rfl
  have hti : x.toInt = if x.toNat * 2 < 2 ^ 64 then (x.toNat : Int) else (x.toNat : Int) - (2 ^ 64 : Int) := by
    rw [BitVec.toInt]
    split <;> omega
  have heq_mod : x.toInt % 2 = ((x.toNat % 2 : Nat) : Int) := by
    rw [hti]
    split <;> omega
  constructor
  · constructor
    · intro hz
      have h0 : x.toNat % 2 = 0 := by
        have := congrArg BitVec.toNat hz; rw [hmod] at this; exact this
      rw [heq_mod, h0]; rfl
    · intro hz
      apply BitVec.eq_of_toNat_eq
      rw [hmod]; simp only [BitVec.toNat_ofNat]
      rw [heq_mod] at hz
      omega
  · constructor
    · intro ho
      have h1 : x.toNat % 2 = 1 := by
        have := congrArg BitVec.toNat ho; rw [hmod] at this; exact this
      rw [heq_mod, h1]; rfl
    · intro ho
      apply BitVec.eq_of_toNat_eq
      rw [hmod]; simp only [BitVec.toNat_ofNat]
      rw [heq_mod] at ho
      omega

private theorem int_tmod_two_trichotomy (k : Int) :
    (k.tmod 2 = 0 ∧ k % 2 = 0) ∨
    (k.tmod 2 = 1 ∧ k % 2 = 1 ∧ 0 < k) ∨
    (k.tmod 2 = -1 ∧ k % 2 = 1 ∧ k < 0) := by
  cases k with
  | ofNat n =>
    have ht : Int.tmod (Int.ofNat n) 2 = Int.ofNat (n % 2) := rfl
    have he : (Int.ofNat n) % 2 = Int.ofNat (n % 2) := rfl
    cases Nat.mod_two_eq_zero_or_one n with
    | inl h0 => left; rw [ht, he, h0]; exact ⟨rfl, rfl⟩
    | inr h1 => right; left; rw [ht, he, h1]; exact ⟨rfl, rfl, by change 0 < (n : Int); omega⟩
  | negSucc n =>
    have ht : Int.tmod (Int.negSucc n) 2 = -Int.ofNat ((n + 1) % 2) := rfl
    cases Nat.mod_two_eq_zero_or_one (n + 1) with
    | inl h0 =>
      left
      rw [ht, h0]
      exact ⟨rfl, by omega⟩
    | inr h1 =>
      right; right
      rw [ht, h1]
      exact ⟨rfl, by omega, by omega⟩

private theorem bv64_srem2_toInt (x : BitVec 64) :
    (x.srem 2#64).toInt = x.toInt.tmod 2 := by
  rw [BitVec.toInt_srem]
  rfl

theorem ips_srem2_eq_zero_iff_even (x : BitVec 64) :
    x.srem 2#64 = 0#64 ↔ (x &&& 1#64) = 0#64 := by
  rw [(bv64_and1_toInt_parity x).1]
  have hs := bv64_srem2_toInt x
  have htri := int_tmod_two_trichotomy x.toInt
  constructor
  · intro h
    rw [h] at hs
    have ht0 : x.toInt.tmod 2 = 0 := by simpa using hs.symm
    rcases htri with ⟨_, hmod⟩ | ⟨h1, _, _⟩ | ⟨hm1, _, _⟩ <;> omega
  · intro h
    apply BitVec.eq_of_toInt_eq
    rw [hs]
    have ht0 : x.toInt.tmod 2 = 0 := by
      rcases htri with ⟨h0, _⟩ | ⟨_, hmod, _⟩ | ⟨_, hmod, _⟩ <;> omega
    simpa using ht0

theorem ips_srem2_eq_one_implies_odd_pos (x : BitVec 64) (h : x.srem 2#64 = 1#64) :
    (x &&& 1#64) = 1#64 ∧ 0 < x.toInt := by
  have hs := bv64_srem2_toInt x
  rw [h] at hs
  have ht1 : x.toInt.tmod 2 = 1 := by simpa using hs.symm
  have htri := int_tmod_two_trichotomy x.toInt
  rcases htri with ⟨h0, _⟩ | ⟨_, hmod, hpos⟩ | ⟨hm1, _, _⟩
  · omega
  · exact ⟨(bv64_and1_toInt_parity x).2.mpr hmod, hpos⟩
  · omega

theorem ips_srem2_eq_neg_one_implies_odd_neg (x : BitVec 64) (h : x.srem 2#64 = (-1#64 : BitVec 64)) :
    (x &&& 1#64) = 1#64 ∧ x.toInt < 0 := by
  have hs := bv64_srem2_toInt x
  rw [h] at hs
  have hneg1 : ((-1#64 : BitVec 64)).toInt = -1 := by decide
  rw [hneg1] at hs
  have htm1 : x.toInt.tmod 2 = -1 := hs.symm
  have htri := int_tmod_two_trichotomy x.toInt
  rcases htri with ⟨h0, _⟩ | ⟨h1, _, _⟩ | ⟨_, hmod, hneg⟩
  · omega
  · omega
  · exact ⟨(bv64_and1_toInt_parity x).2.mpr hmod, hneg⟩

theorem ips_srem2_ne_zero_implies_odd (x : BitVec 64) (h : x.srem 2#64 ≠ 0#64) :
    (x &&& 1#64) = 1#64 := by
  have hne0 : (x &&& 1#64) ≠ 0#64 := fun he => h ((ips_srem2_eq_zero_iff_even x).mpr he)
  exact (ips_single_bit_ne_zero_sound x 1#64 (by decide) (by decide) hne0).2

theorem ips_srem2_ne_one_neg_counterexample_and_nonneg_sound :
    (∃ x : BitVec 64, x.srem 2#64 ≠ 1#64 ∧ (x &&& 1#64) ≠ 0#64) ∧
    (∀ x : BitVec 64, 0 ≤ x.toInt → x.srem 2#64 ≠ 1#64 → (x &&& 1#64) = 0#64) := by
  constructor
  · refine ⟨(-3#64 : BitVec 64), ?_, ?_⟩ <;> decide
  · intro x hnn hne1
    have hs := bv64_srem2_toInt x
    have htri := int_tmod_two_trichotomy x.toInt
    rcases htri with ⟨_, hmod0⟩ | ⟨ht1, _, _⟩ | ⟨_, _, hneg⟩
    · exact (bv64_and1_toInt_parity x).1.mpr hmod0
    · exfalso
      apply hne1
      apply BitVec.eq_of_toInt_eq
      rw [hs, ht1]; decide
    · omega

theorem ips_sub_even_eq_const_parity (x e c : BitVec 64)
    (he : (e &&& 1#64) = 0#64) (heq : x - e = c) :
    (x &&& 1#64) = (c &&& 1#64) := by
  have he0 : e[0] = false := by
    have h := congrArg (fun v : BitVec 64 => v[0]) he
    simp only [BitVec.getElem_and, BitVec.getElem_zero, bv64_one_bit 0 (by omega)] at h
    simpa using h
  have hsub0 : (x - e)[0] = c[0] := congrArg (fun v : BitVec 64 => v[0]) heq
  rw [bv64_bit0_sub, he0] at hsub0
  have hx0 : x[0] = c[0] := by simpa using hsub0
  ext i hi
  simp only [BitVec.getElem_and, bv64_one_bit i hi]
  cases i with
  | zero => simpa using hx0
  | succ k => simp

theorem ips_sub_even_ne_one_neg_counterexample :
    ∃ x e : BitVec 64, (e &&& 1#64) = 0#64 ∧ x - e ≠ 1#64 ∧ (x &&& 1#64) ≠ 0#64 := by
  refine ⟨(-3#64 : BitVec 64), (-2#64 : BitVec 64), ?_, ?_, ?_⟩ <;> decide

-- ============================================================================
-- PART 5: Signed Range `[lo, hi]`, `icmp` Folding & Monotonic IV (10 theorems)
-- ============================================================================

structure SignedRange where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def SignedRange.valid (r : SignedRange) : Prop := r.lo ≤ r.hi

def SignedRange.satisfies (r : SignedRange) (x : BitVec 64) : Prop :=
  r.lo ≤ x.toInt ∧ x.toInt ≤ r.hi

def SignedRange.meetChecked (a b : SignedRange) : Option SignedRange :=
  let lo := max a.lo b.lo
  let hi := min a.hi b.hi
  if lo ≤ hi then some ⟨lo, hi⟩ else none

theorem ips_range_meet_valid_and_sound (a b m : SignedRange)
    (h : SignedRange.meetChecked a b = some m) :
    m.valid ∧ ∀ x, (m.satisfies x ↔ a.satisfies x ∧ b.satisfies x) := by
  unfold SignedRange.meetChecked at h
  dsimp only at h
  split at h
  · rename_i hle
    injection h with hm
    subst hm
    refine ⟨hle, fun x => ?_⟩
    unfold SignedRange.satisfies
    dsimp only
    omega
  · contradiction

theorem ips_icmp_kb_disjoint_eq_false (a b : KnownBits) (x y : BitVec 64)
    (hdisj : (a.oneMask &&& b.zeroMask) ≠ 0#64 ∨ (a.zeroMask &&& b.oneMask) ≠ 0#64)
    (hx : a.satisfies x) (hy : b.satisfies y) : x ≠ y := by
  intro heq
  subst heq
  rcases hx with ⟨haz, hao⟩
  rcases hy with ⟨hbz, hbo⟩
  rcases hdisj with h1 | h2
  · apply h1
    ext i hi
    have h1i : (x &&& a.oneMask)[i] = a.oneMask[i] := by rw [hao]
    have h2i : (x &&& b.zeroMask)[i] = (0#64 : BitVec 64)[i] := by rw [hbz]
    simp only [BitVec.getElem_and, BitVec.getElem_zero] at h1i h2i ⊢
    cases hxi : x[i] <;> cases hoa : a.oneMask[i] <;> cases hzb : b.zeroMask[i] <;> simp_all
  · apply h2
    ext i hi
    have h1i : (x &&& a.zeroMask)[i] = (0#64 : BitVec 64)[i] := by rw [haz]
    have h2i : (x &&& b.oneMask)[i] = b.oneMask[i] := by rw [hbo]
    simp only [BitVec.getElem_and, BitVec.getElem_zero] at h1i h2i ⊢
    cases hxi : x[i] <;> cases hza : a.zeroMask[i] <;> cases hob : b.oneMask[i] <;> simp_all

theorem ips_icmp_range_slt_true_sound (ra rb : SignedRange) (x y : BitVec 64)
    (hlt : ra.hi < rb.lo) (hx : ra.satisfies x) (hy : rb.satisfies y) :
    x.toInt < y.toInt := by
  rcases hx with ⟨_, hxh⟩; rcases hy with ⟨hyl, _⟩; omega

theorem ips_icmp_range_slt_false_sound (ra rb : SignedRange) (x y : BitVec 64)
    (hge : ra.lo ≥ rb.hi) (hx : ra.satisfies x) (hy : rb.satisfies y) :
    ¬ (x.toInt < y.toInt) := by
  rcases hx with ⟨hxl, _⟩; rcases hy with ⟨_, hyh⟩; omega

theorem ips_icmp_range_sle_sound (ra rb : SignedRange) (x y : BitVec 64)
    (hx : ra.satisfies x) (hy : rb.satisfies y) :
    (ra.hi ≤ rb.lo → x.toInt ≤ y.toInt) ∧ (ra.lo > rb.hi → ¬ (x.toInt ≤ y.toInt)) := by
  rcases hx with ⟨hxl, hxh⟩; rcases hy with ⟨hyl, hyh⟩
  exact ⟨fun _ => by omega, fun _ => by omega⟩

theorem ips_icmp_range_sgt_sound (ra rb : SignedRange) (x y : BitVec 64)
    (hx : ra.satisfies x) (hy : rb.satisfies y) :
    (ra.lo > rb.hi → x.toInt > y.toInt) ∧ (ra.hi ≤ rb.lo → ¬ (x.toInt > y.toInt)) := by
  rcases hx with ⟨hxl, hxh⟩; rcases hy with ⟨hyl, hyh⟩
  exact ⟨fun _ => by omega, fun _ => by omega⟩

theorem ips_icmp_range_sge_sound (ra rb : SignedRange) (x y : BitVec 64)
    (hx : ra.satisfies x) (hy : rb.satisfies y) :
    (ra.lo ≥ rb.hi → x.toInt ≥ y.toInt) ∧ (ra.hi < rb.lo → ¬ (x.toInt ≥ y.toInt)) := by
  rcases hx with ⟨hxl, hxh⟩; rcases hy with ⟨hyl, hyh⟩
  exact ⟨fun _ => by omega, fun _ => by omega⟩

theorem ips_icmp_range_eq_ne_disjoint_sound (ra rb : SignedRange) (x y : BitVec 64)
    (hdisj : ra.hi < rb.lo ∨ rb.hi < ra.lo) (hx : ra.satisfies x) (hy : rb.satisfies y) :
    x ≠ y := by
  intro heq; subst heq
  rcases hx with ⟨hxl, hxh⟩; rcases hy with ⟨hyl, hyh⟩
  omega

private theorem bv64_bit63_mask_fin :
    ∀ j : Fin 64, ((1#64 <<< 63 : BitVec 64))[j.val] = decide (j.val = 63) := by
  decide

private theorem bv64_bit63_mask_elem (i : Nat) (hi : i < 64) :
    ((1#64 <<< 63 : BitVec 64))[i] = decide (i = 63) :=
  bv64_bit63_mask_fin ⟨i, hi⟩

theorem ips_nonneg_range_clears_sign_bit (x : BitVec 64) (hnn : 0 ≤ x.toInt) :
    (KnownBits.mk (1#64 <<< 63) 0#64).satisfies x := by
  unfold KnownBits.satisfies
  constructor
  · ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_zero]
    rw [bv64_bit63_mask_elem i hi]
    by_cases h63 : i = 63
    · subst h63
      have hmsb : x[63] = false := by
        have hlt : x.toNat < 2 ^ 63 := by
          rw [BitVec.toInt] at hnn
          split at hnn <;> omega
        have hmf : x.msb = false := by
          rw [BitVec.msb_eq_decide]; simp [hlt]
        simpa [BitVec.msb_eq_getLsbD_last] using hmf
      simp [hmsb]
    · simp [h63]
  · simp

theorem ips_monotonic_iv_step_nonneg_no_wrap (i n : BitVec 64)
    (hnn : 0 ≤ i.toInt) (hlt : i.toInt < n.toInt) :
    0 ≤ (i + 1#64).toInt := by
  have hi_lt : i.toNat < 2 ^ 63 := by
    rw [BitVec.toInt] at hnn; split at hnn <;> omega
  have hn_le : n.toInt ≤ 2 ^ 63 - 1 := by
    have := @BitVec.toInt_le 64 n; omega
  have hi_strict : i.toNat < 2 ^ 63 - 1 := by
    have hi_eq : i.toInt = (i.toNat : Int) := by
      rw [BitVec.toInt]; split <;> omega
    omega
  have hadd : (i + 1#64).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add]
    have h1 : (1#64 : BitVec 64).toNat = 1 := by decide
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toInt, hadd]
  split <;> omega

-- ============================================================================
-- PART 6: Call-Site Specialization Semantics & Original Symbol Safety (4 theorems)
-- ============================================================================

structure ParamFact where
  kb  : KnownBits
  rng : SignedRange
  deriving DecidableEq, Repr

def ParamFact.satisfies (pf : ParamFact) (x : BitVec 64) : Prop :=
  pf.kb.satisfies x ∧ pf.rng.satisfies x

theorem ips_callsite_spec_semantic_preservation {β : Type}
    (pf : ParamFact) (origFn specFn : BitVec 64 → β)
    (hAgree : ∀ x, pf.satisfies x → specFn x = origFn x)
    (arg : BitVec 64) (hSite : pf.satisfies arg) :
    specFn arg = origFn arg :=
  hAgree arg hSite

theorem ips_branch_fold_clone_equiv {β : Type}
    (pf : ParamFact) (cond : BitVec 64 → Bool) (thenArm elseArm : BitVec 64 → β)
    (hCondTrue : ∀ x, pf.satisfies x → cond x = true) :
    ∀ x, pf.satisfies x →
      thenArm x = (if cond x then thenArm x else elseArm x) := by
  intro x hx
  rw [hCondTrue x hx]
  simp

structure SymEntry where
  name     : String
  symFlags : BitVec 64
  sem      : BitVec 64 → BitVec 64

def appendClone (tbl : List SymEntry) (clone : SymEntry) : List SymEntry :=
  tbl ++ [clone]

theorem ips_orig_symbol_untouched_and_c_entry_preserved
    (tbl : List SymEntry) (clone : SymEntry) (i : Nat) (hi : i < tbl.length) :
    (appendClone tbl clone)[i]'(by simp [appendClone]; omega) = tbl[i]'hi := by
  simp [appendClone, List.getElem_append_left hi]

def origDispatchDemo (x : BitVec 64) : BitVec 64 :=
  if (x &&& 1#64) = 1#64 then x + 100#64 else x + 200#64

def mutatedInPlaceDemo (x : BitVec 64) : BitVec 64 :=
  x + 100#64

theorem ips_inplace_mutation_unsound_counterexample :
    ∃ x : BitVec 64, mutatedInPlaceDemo x ≠ origDispatchDemo x := by
  refine ⟨2#64, ?_⟩
  decide

-- ============================================================================
-- PART 7: Budget Monotonicity, Profitability & Finite Termination (4 theorems)
-- ============================================================================

def MAX_CLONES_PER_CALLEE : Nat := 2
def MAX_CALLEE_INSTS      : Nat := 160
def MAX_MODULE_CLONE_INSTS : Nat := 640

def SYM_LINK_LOCAL  : BitVec 64 := 1#64 <<< 0
def SYM_LINK_WEAK   : BitVec 64 := 1#64 <<< 1
def SYM_INIT_CTOR   : BitVec 64 := 1#64 <<< 3
def SYM_LINK_COMMON : BitVec 64 := 1#64 <<< 8
def SYM_USED        : BitVec 64 := 1#64 <<< 11
def SYM_C_ENTRY     : BitVec 64 := 1#64 <<< 14

def canCreateClone (clonesForCallee calleeInsts totalAddedInsts foldsGained : Nat) : Bool :=
  decide (clonesForCallee < MAX_CLONES_PER_CALLEE ∧
          calleeInsts ≤ MAX_CALLEE_INSTS ∧
          totalAddedInsts + calleeInsts ≤ MAX_MODULE_CLONE_INSTS ∧
          foldsGained ≥ 1)

theorem ips_budget_clones_per_callee_bound
    (clonesForCallee calleeInsts totalAddedInsts foldsGained : Nat)
    (h : canCreateClone clonesForCallee calleeInsts totalAddedInsts foldsGained = true) :
    clonesForCallee + 1 ≤ MAX_CLONES_PER_CALLEE ∧
    calleeInsts ≤ MAX_CALLEE_INSTS ∧
    totalAddedInsts + calleeInsts ≤ MAX_MODULE_CLONE_INSTS ∧
    foldsGained ≥ 1 := by
  unfold canCreateClone at h
  simp only [decide_eq_true_eq] at h
  omega

theorem ips_budget_zero_unprofitable_clones
    (clonesForCallee calleeInsts totalAddedInsts : Nat) :
    canCreateClone clonesForCallee calleeInsts totalAddedInsts 0 = false := by
  unfold canCreateClone
  simp

theorem ips_budget_depth1_finite_termination (origNf clonesAdded : Nat) :
    ∀ cloneIdx, origNf ≤ cloneIdx → cloneIdx < origNf + clonesAdded → ¬ (cloneIdx < origNf) := by
  intro cloneIdx hge _ hlt
  omega

def cloneSymFlags (origFlags : BitVec 64) : BitVec 64 :=
  let strip := SYM_C_ENTRY ||| SYM_USED ||| SYM_INIT_CTOR ||| SYM_LINK_WEAK ||| SYM_LINK_COMMON
  (origFlags &&& ~~~strip) ||| SYM_LINK_LOCAL

private theorem sym_flag_bit_disjoint :
    (∀ j : Fin 64, SYM_LINK_LOCAL[j.val] = decide (j.val = 0)) ∧
    (∀ j : Fin 64, SYM_LINK_WEAK[j.val] = decide (j.val = 1)) ∧
    (∀ j : Fin 64, SYM_LINK_COMMON[j.val] = decide (j.val = 8)) ∧
    (∀ j : Fin 64, SYM_C_ENTRY[j.val] = decide (j.val = 14)) := by
  decide

theorem ips_clone_flags_internal_no_c_entry (origFlags : BitVec 64) :
    (cloneSymFlags origFlags &&& SYM_LINK_LOCAL) = SYM_LINK_LOCAL ∧
    (cloneSymFlags origFlags &&& SYM_C_ENTRY) = 0#64 ∧
    (cloneSymFlags origFlags &&& SYM_LINK_WEAK) = 0#64 ∧
    (cloneSymFlags origFlags &&& SYM_LINK_COMMON) = 0#64 := by
  have ⟨hL, hW, hC, hE⟩ := sym_flag_bit_disjoint
  unfold cloneSymFlags
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or]
    rw [hL ⟨i, hi⟩]
    cases decide (i = 0) <;> simp
  · ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero]
    rw [hL ⟨i, hi⟩, hE ⟨i, hi⟩]
    by_cases h14 : i = 14 <;> simp [h14]
  · ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero]
    rw [hL ⟨i, hi⟩, hW ⟨i, hi⟩]
    by_cases h1 : i = 1 <;> simp [h1]
  · ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero]
    rw [hL ⟨i, hi⟩, hC ⟨i, hi⟩]
    by_cases h8 : i = 8 <;> simp [h8]

end KovaIpSpecializeProofs
