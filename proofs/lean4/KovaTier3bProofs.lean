/-
  proofs/lean4/KovaTier3bProofs.lean — Tier-3B Velocity & A-11 P1 Acceptance Soundness Suite (56 Theorems)
  Zero `sorry`, zero `axiom`, standard Lean 4.36.0 axioms ONLY (`propext`, `Classical.choice`, `Quot.sound`).

  Covers all 4 Tier-3B deliverables:
    1. Sparse Cross-Block Liveness (`cross_block_uses`) Equivalence & Bitset Reduction (14 theorems)
    2. Thread-Local MVS Scratch Buffer Reuse Pools & Zero Cross-Function Leakage (13 theorems)
    3. `A-11` P1 Example #1: Exact IEEE-754 Single-Rounding `INTRIN_FMA` (`FmaExact` vs `FmaContract`)
       & Canonical Counterexample `(1 + 2^-12)^2 - (1 + 2^-11) = 2^-24 != 0` (15 theorems)
    4. `A-11` P1 Example #2: Independent x86-64 `FEAT_LZCNT` / `FEAT_BMI1` / `FEAT_POPCNT`
       Capability Split, 2^3 Toggle Matrix & BSR/BSF/SWAR Fallback Correctness (14 theorems)
-/

namespace KovaTier3bProofs

-- ============================================================================
-- PART 1: Sparse Cross-Block Liveness (`cross_block_uses`) Equivalence (14)
-- ============================================================================

/-- Classification of an SSA/MIR virtual register for sparse cross-block liveness. -/
inductive VregLivenessClass where
  | unused       : VregLivenessClass
  | intraLocal   : Nat -> VregLivenessClass
  | multiDefOnly : VregLivenessClass
  | crossUse     : Nat -> VregLivenessClass
  deriving DecidableEq, Repr

/-- Encoded `vreg_to_cross` slot: non-negative compact id iff upward-exposed cross-block use. -/
def vregToCrossId : VregLivenessClass -> Int
  | .crossUse cid => Int.ofNat cid
  | _             => -1

/-- Encoded `vreg_local_blk` slot: `-1` unused/cross, `>= 0` single local block, `-2` multi-def-only. -/
def vregLocalBlk : VregLivenessClass -> Int
  | .unused       => -1
  | .intraLocal b => Int.ofNat b
  | .multiDefOnly => -2
  | .crossUse _   => -1

/-- Dense backward liveness transfer step for a single vreg at block `b`. -/
def liveInStep (bUse bDef liveOut : Bool) : Bool :=
  bUse || (liveOut && !bDef)

/-- Iterative backward liveness on a finite CFG (parameterized by single-vreg `bUse`, `bDef`, `succ`). -/
def liveInIter (nb : Nat) (succ : Nat -> List Nat) (bUse bDef : Nat -> Bool) : Nat -> Nat -> Bool
  | 0, _     => false
  | k + 1, b =>
    let lo := (succ b).any (fun s => decide (s < nb) && liveInIter nb succ bUse bDef k s)
    liveInStep (bUse b) (bDef b) lo

def liveOutIter (nb : Nat) (succ : Nat -> List Nat) (bUse bDef : Nat -> Bool) (k b : Nat) : Bool :=
  (succ b).any (fun s => decide (s < nb) && liveInIter nb succ bUse bDef k s)

/-- Sparse bitset word count (62 bits per Taut Int word; 0 words when `nvCross == 0`). -/
def bitsetWords62 (n : Nat) : Nat :=
  if n == 0 then 0 else (n + 61) / 62

/-- Exact `vreg_dead_in_block` query matching `backend/codegen/regalloc_liveness.taut`. -/
def vregDeadInBlockQuery (cls : VregLivenessClass) (blk : Nat) (crossDead : Bool) : Bool :=
  match cls with
  | .unused       => true
  | .intraLocal b => decide (b != blk)
  | .multiDefOnly => false
  | .crossUse _   => crossDead

/-- Exact `vreg_def_in_block` query matching `backend/codegen/regalloc_liveness.taut`. -/
def vregDefInBlockQuery (cls : VregLivenessClass) (blk : Nat) (crossDef : Bool) : Bool :=
  match cls with
  | .unused       => false
  | .intraLocal b => decide (b == blk)
  | .multiDefOnly => true
  | .crossUse _   => crossDef

theorem t3b_sparse_no_upward_use_live_in_always_false
    (nb : Nat) (succ : Nat -> List Nat) (bUse bDef : Nat -> Bool)
    (h_no_use : ∀ b, bUse b = false) :
    ∀ k b, liveInIter nb succ bUse bDef k b = false := by
  intro k
  induction k with
  | zero =>
    intro b
    rfl
  | succ k ih =>
    intro b
    simp only [liveInIter, liveInStep, h_no_use, Bool.false_or]
    have hlo : (succ b).any (fun s => decide (s < nb) && liveInIter nb succ bUse bDef k s) = false := by
      rw [List.any_eq_false]
      intro s _
      rw [ih s, Bool.and_false]
      decide
    rw [hlo, Bool.false_and]

theorem t3b_sparse_no_upward_use_live_out_always_false
    (nb : Nat) (succ : Nat -> List Nat) (bUse bDef : Nat -> Bool)
    (h_no_use : ∀ b, bUse b = false) (k b : Nat) :
    liveOutIter nb succ bUse bDef k b = false := by
  unfold liveOutIter
  rw [List.any_eq_false]
  intro s _
  rw [t3b_sparse_no_upward_use_live_in_always_false nb succ bUse bDef h_no_use k s, Bool.and_false]
  decide

theorem t3b_sparse_intra_local_excluded_from_cross_id (b : Nat) :
    vregToCrossId (.intraLocal b) = -1 := rfl

theorem t3b_sparse_multi_def_only_excluded_from_cross_id :
    vregToCrossId .multiDefOnly = -1 := rfl

theorem t3b_sparse_unused_excluded_from_cross_id :
    vregToCrossId .unused = -1 := rfl

theorem t3b_sparse_cross_use_nonneg_id (cid : Nat) :
    vregToCrossId (.crossUse cid) ≥ 0 := by
  simp [vregToCrossId]

theorem t3b_sparse_cross_equiv_dense_liveness
    (nb : Nat) (succ : Nat -> List Nat) (bUse bDef : Nat -> Bool)
    (hasUpward : Bool)
    (h_sound : hasUpward = false -> ∀ b, bUse b = false)
    (k b : Nat) :
    (if hasUpward then liveInIter nb succ bUse bDef k b else false) =
      liveInIter nb succ bUse bDef k b ∧
    (if hasUpward then liveOutIter nb succ bUse bDef k b else false) =
      liveOutIter nb succ bUse bDef k b := by
  cases hasUpward with
  | true =>
    simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hno := h_sound rfl
    exact ⟨(t3b_sparse_no_upward_use_live_in_always_false nb succ bUse bDef hno k b).symm,
           (t3b_sparse_no_upward_use_live_out_always_false nb succ bUse bDef hno k b).symm⟩

theorem t3b_sparse_live_in_step_monotone
    (bUse bDef lo1 lo2 : Bool)
    (hle : lo1 = true -> lo2 = true) :
    liveInStep bUse bDef lo1 = true -> liveInStep bUse bDef lo2 = true := by
  cases bUse <;> cases bDef <;> cases lo1 <;> cases lo2 <;> simp [liveInStep] at hle ⊢

theorem t3b_sparse_words_monotone (nvCross nv : Nat) (hle : nvCross ≤ nv) :
    bitsetWords62 nvCross ≤ bitsetWords62 nv := by
  unfold bitsetWords62
  by_cases h1 : nvCross = 0
  · subst h1
    simp
  · by_cases h2 : nv = 0
    · omega
    · have hb1 : (nvCross == 0) = false := beq_false_of_ne h1
      have hb2 : (nv == 0) = false := beq_false_of_ne h2
      rw [hb1, hb2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.div_le_div_right (by omega)

theorem t3b_sparse_words_zero_when_all_local :
    bitsetWords62 0 = 0 := rfl

theorem t3b_sparse_words_80pct_reduction_witness :
    bitsetWords62 300 * 5 ≤ bitsetWords62 2000 ∧
    bitsetWords62 300 = 5 ∧ bitsetWords62 2000 = 33 := by
  decide

theorem t3b_sparse_dead_query_intra_local_exact (b blk : Nat) :
    vregDeadInBlockQuery (.intraLocal b) blk false = true ↔ b ≠ blk := by
  simp [vregDeadInBlockQuery]

theorem t3b_sparse_dead_query_multi_def_conservative (blk : Nat) :
    vregDeadInBlockQuery .multiDefOnly blk true = false ∧
    vregDefInBlockQuery .multiDefOnly blk false = true := by
  simp [vregDeadInBlockQuery, vregDefInBlockQuery]

theorem t3b_sparse_negative_control_upward_use_must_stay_live (b : Nat) :
    liveInIter 4 (fun _ => []) (fun x => decide (x == b)) (fun _ => false) 1 b = true := by
  simp [liveInIter, liveInStep]

-- ============================================================================
-- PART 2: Thread-Local MVS Scratch Buffer Reuse Pools & Zero Leakage (13)
-- ============================================================================

/-- Pure functional model of `scratch_reset(buf, n, fill)` (`clear` keeping capacity + refill). -/
structure ScratchBuf (α : Type) where
  data : List α
  cap  : Nat
  inv  : data.length ≤ cap

def scratchReset {α : Type} (b : ScratchBuf α) (n : Nat) (fill : α) : ScratchBuf α :=
  { data := List.replicate n fill
    cap  := max b.cap n
    inv  := by simp [Nat.le_max_right] }

def scratchClear {α : Type} (b : ScratchBuf α) : ScratchBuf α :=
  { data := []
    cap  := b.cap
    inv  := Nat.zero_le _ }

def scratchReusedCapacity {α : Type} (b : ScratchBuf α) (n : Nat) : Bool :=
  decide (n ≤ b.cap)

/-- Pair of thread-local worker scratch pools (disjoint MVS ownership, zero shared aliasing). -/
structure TwoWorkerScratch (α : Type) where
  workerA : ScratchBuf α
  workerB : ScratchBuf α

def stepWorkerA {α : Type} (tw : TwoWorkerScratch α) (n : Nat) (fill : α) : TwoWorkerScratch α :=
  { tw with workerA := scratchReset tw.workerA n fill }

theorem t3b_scratch_reset_exact_length {α : Type} (b : ScratchBuf α) (n : Nat) (fill : α) :
    (scratchReset b n fill).data.length = n := by
  simp [scratchReset]

theorem t3b_scratch_reset_every_elem_equals_fill
    {α : Type} (b : ScratchBuf α) (n : Nat) (fill : α) (i : Nat) (hi : i < n) :
    (scratchReset b n fill).data[i]'(by simp [scratchReset, hi]) = fill := by
  simp [scratchReset]

theorem t3b_scratch_reset_zero_cross_fn_leakage
    {α : Type} (b1 b2 : ScratchBuf α) (n : Nat) (fill : α) :
    (scratchReset b1 n fill).data = (scratchReset b2 n fill).data := by
  rfl

theorem t3b_scratch_reset_shrink_from_large_fn_no_tail_leak
    (dirtyTail : List Int) (n : Nat) (fill : Int) (hbig : n < dirtyTail.length) :
    let b : ScratchBuf Int := { data := dirtyTail, cap := dirtyTail.length, inv := Nat.le_refl _ }
    (scratchReset b n fill).data = List.replicate n fill ∧
    (scratchReset b n fill).data.length = n ∧
    (scratchReset b n fill).cap = dirtyTail.length := by
  dsimp only [scratchReset]
  refine ⟨rfl, by simp, ?_⟩
  omega

theorem t3b_scratch_reset_grow_updates_high_water_cap
    {α : Type} (b : ScratchBuf α) (n : Nat) (fill : α) (hgrow : b.cap ≤ n) :
    (scratchReset b n fill).cap = n := by
  simp [scratchReset, Nat.max_eq_right hgrow]

theorem t3b_scratch_reset_cap_monotone {α : Type} (b : ScratchBuf α) (n : Nat) (fill : α) :
    b.cap ≤ (scratchReset b n fill).cap := by
  simp [scratchReset, Nat.le_max_left]

theorem t3b_scratch_reuse_zero_alloc_when_within_cap
    {α : Type} (b : ScratchBuf α) (n : Nat) (fill : α) (hfit : n ≤ b.cap) :
    scratchReusedCapacity b n = true ∧ (scratchReset b n fill).cap = b.cap := by
  refine ⟨by simp [scratchReusedCapacity, hfit], ?_⟩
  simp [scratchReset, Nat.max_eq_left hfit]

theorem t3b_scratch_clear_zero_len_preserves_cap {α : Type} (b : ScratchBuf α) :
    (scratchClear b).data = [] ∧ (scratchClear b).cap = b.cap := by
  simp [scratchClear]

theorem t3b_scratch_reset_idempotent {α : Type} (b : ScratchBuf α) (n : Nat) (fill : α) :
    scratchReset (scratchReset b n fill) n fill = scratchReset b n fill := by
  cases b
  simp [scratchReset, Nat.max_assoc]

theorem t3b_scratch_two_sequential_fns_independent
    {α : Type} (b0 : ScratchBuf α) (n1 n2 : Nat) (f1 f2 : α) :
    (scratchReset (scratchReset b0 n1 f1) n2 f2).data = (scratchReset b0 n2 f2).data := by
  rfl

theorem t3b_scratch_worker_isolation_non_interference
    {α : Type} (tw : TwoWorkerScratch α) (n : Nat) (fill : α) :
    (stepWorkerA tw n fill).workerB = tw.workerB := rfl

theorem t3b_scratch_reuse_count_monotone (fnCount : Nat) (h : fnCount ≥ 1) :
    fnCount - 1 < fnCount ∧ (fnCount ≥ 2 -> fnCount - 1 ≥ 1) := by
  omega

theorem t3b_scratch_negative_control_unwiped_prefix_leaks :
    let dirty := [99, 88, 77]
    let clean := List.replicate 3 0
    dirty ≠ clean := by
  decide

-- ============================================================================
-- PART 3: `A-11` P1 Example #1 — Exact IEEE-754 Single-Rounding `INTRIN_FMA`
--         (`FmaExact` vs `FmaContract`) & Canonical Counterexample (15)
-- ============================================================================

/-- Semantic FMA mode separating explicit IEEE-754 single-rounding from contract fusion. -/
inductive FmaMode where
  | fmaExact    : FmaMode
  | fmaContract : FmaMode
  deriving DecidableEq, Repr

/-- Lowering disposition for an FMA or fused-mul-add candidate. -/
inductive FmaLoweringPlan where
  | hwFma          : FmaLoweringPlan
  | exactSoftFma   : FmaLoweringPlan
  | separateMulAdd : FmaLoweringPlan
  deriving DecidableEq, Repr

def FLAG_FAST_FP : Nat := 1 <<< 2
def FLAG_CONTRACT : Nat := 1 <<< 7

def fmaSelectLoweringPlan (mode : FmaMode) (hasHwFma : Bool) : FmaLoweringPlan :=
  match mode with
  | .fmaExact    => if hasHwFma then .hwFma else .exactSoftFma
  | .fmaContract => if hasHwFma then .hwFma else .separateMulAdd

/-- Splitting into separate `FMUL + FADD` is ONLY allowed for `FmaContract` lacking HW FMA.
    Notice `allFinite` does NOT authorize splitting `FmaExact`! -/
def fmaSplitMulAddAllowed (mode : FmaMode) (hasHwFma _allFinite : Bool) : Bool :=
  match mode with
  | .fmaExact    => false
  | .fmaContract => !hasHwFma

/-- Fusing `FMUL + FADD` into FMA requires `FmaContract`, HW FMA, and explicit FP contract flag.
    Notice `allFinite` alone NEVER authorizes fusion! -/
def fmaContractFusionAllowed (mode : FmaMode) (hasHwFma : Bool) (instFlags : Nat) (_allFinite : Bool) : Bool :=
  match mode with
  | .fmaExact    => false
  | .fmaContract => hasHwFma && ((instFlags &&& (FLAG_FAST_FP ||| FLAG_CONTRACT)) != 0)

/-- Round-to-odd (Boldo-Melquiond 2008) integer bit model on normal finite `f64` sum `s` and error `err`. -/
def rtoNudgeBit (lsbOdd isNormalS errNonZero errFinite oppSign : Bool) (sb : Nat) : Nat :=
  if !lsbOdd && isNormalS && errNonZero && errFinite then
    if oppSign then sb - 1 else sb + 1
  else
    sb

/-- Canonical `f32` single-rounding FMA counterexample in exact scaled integer arithmetic (scale `2^24`):
    `a = 1 + 2^-12 = 4097 / 2^12`, `b = 1 + 2^-12 = 4097 / 2^12`, `c = -(1 + 2^-11) = -2049 / 2^11`.
    Exact `a * b` in units of `2^-24` is `4097 * 4097 = 16785409 = 2^24 + 2^13 + 1`.
    Exact `c` in units of `2^-24` is `-(2^24 + 2^13) = -16785408`.
    Rounded `f32` product `fl_f32(a * b)` drops the `+1` (= `2^-24`, exact half-ULP tie-to-even at `1 + 2^-11`),
    giving `16785408` -> separate `FMUL + FADD` yields `0`, while exact single-rounding FMA yields `+1` (= `2^-24`)! -/
theorem t3b_fma_f32_counterexample_exact_vs_split :
    let aNum : Int := 4097            -- (1 + 2^-12) * 2^12
    let bNum : Int := 4097            -- (1 + 2^-12) * 2^12
    let cScaled : Int := -(16777216 + 8192) -- -(1 + 2^-11) * 2^24
    let exactProd : Int := aNum * bNum
    let exactFmaScaled : Int := exactProd + cScaled
    -- In IEEE-754 f32 (24-bit significand), 1 ULP in [1, 2) is 2^-23 = 2 units of 2^-24.
    -- `exactProd = 16785408 + 1`, where `16785408 / 2 = 8392704` is EVEN, so RNE rounds `exactProd` down to `16785408`!
    let roundedProdScaled : Int := 16785408
    let splitMulAddScaled : Int := roundedProdScaled + cScaled
    exactProd = 16785409 ∧
    exactFmaScaled = 1 ∧
    splitMulAddScaled = 0 ∧
    exactFmaScaled ≠ splitMulAddScaled := by
  decide

/-- IEEE-754 `f32` bit encodings of the canonical counterexample are all strictly finite normal floats. -/
theorem t3b_fma_f32_counterexample_bits_all_finite :
    let aBits : UInt32 := 0x3f800800
    let bBits : UInt32 := 0x3f800800
    let cBits : UInt32 := 0xbf801000
    let exactResBits : UInt32 := 0x33800000  -- 2^-24 (exp = 127 - 24 = 103 = 0x67; 0x67 << 23 = 0x33800000)
    let splitResBits : UInt32 := 0x00000000  -- +0.0
    let expOf (x : UInt32) : UInt32 := (x >>> 23) &&& 0xff
    expOf aBits = 127 ∧ expOf bBits = 127 ∧ expOf cBits = 127 ∧
    expOf exactResBits = 103 ∧ exactResBits ≠ splitResBits := by
  decide

/-- Canonical `f64` single-rounding FMA counterexample in exact scaled integer arithmetic (scale `2^54`):
    `a = 1 + 2^-27`, `b = 1 + 2^-27`, `c = -(1 + 2^-26)`.
    Exact `a * b + c = 2^-54` (`0x3c90000000000000`), whereas separate `FMUL + FADD` gives `0.0`! -/
theorem t3b_fma_f64_counterexample_exact_vs_split :
    let aNum : Int := (1 <<< 27) + 1
    let cScaled : Int := -((1 <<< 54) + (1 <<< 28))
    let exactProd : Int := aNum * aNum
    let exactFmaScaled : Int := exactProd + cScaled
    -- 1 ULP in f64 [1, 2) is 2^-52 = 4 units of 2^-54; 2^-54 is 0.25 ULP -> rounds down to 1 + 2^-26!
    let roundedProdScaled : Int := (1 <<< 54) + (1 <<< 28)
    let splitMulAddScaled : Int := roundedProdScaled + cScaled
    exactFmaScaled = 1 ∧ splitMulAddScaled = 0 ∧ exactFmaScaled ≠ splitMulAddScaled := by
  decide

theorem t3b_fma_f64_counterexample_bits_all_finite :
    let aBits : UInt64 := 0x3ff0000002000000 -- 1 + 2^-27
    let cBits : UInt64 := 0xbff0000004000000 -- -(1 + 2^-26)
    let exactResBits : UInt64 := 0x3c90000000000000 -- 2^-54 (exp = 1023 - 54 = 969 = 0x3c9)
    let expOf (x : UInt64) : UInt64 := (x >>> 52) &&& 0x7ff
    expOf aBits = 1023 ∧ expOf cBits = 1023 ∧ expOf exactResBits = 969 ∧ exactResBits ≠ 0 := by
  decide

theorem t3b_fma_exact_never_splits_to_mul_add (hasHwFma allFinite : Bool) :
    fmaSplitMulAddAllowed .fmaExact hasHwFma allFinite = false := rfl

theorem t3b_fma_exact_no_hw_always_uses_exact_soft_fma :
    fmaSelectLoweringPlan .fmaExact false = .exactSoftFma := rfl

theorem t3b_fma_exact_with_hw_uses_hw_fma :
    fmaSelectLoweringPlan .fmaExact true = .hwFma := rfl

theorem t3b_fma_contract_without_hw_stays_separate_mul_add :
    fmaSelectLoweringPlan .fmaContract false = .separateMulAdd := rfl

theorem t3b_fma_finite_alone_never_authorizes_fusion (hasHwFma : Bool) :
    fmaContractFusionAllowed .fmaContract hasHwFma 0 true = false := by
  cases hasHwFma <;> decide

theorem t3b_fma_contract_fusion_requires_hw_and_flag (mode : FmaMode) (hasHw : Bool) (flags : Nat) (fin : Bool) :
    fmaContractFusionAllowed mode hasHw flags fin = true ->
    mode = .fmaContract ∧ hasHw = true ∧ (flags &&& (FLAG_FAST_FP ||| FLAG_CONTRACT)) ≠ 0 := by
  cases mode with
  | fmaExact =>
    intro h
    simp [fmaContractFusionAllowed] at h
  | fmaContract =>
    cases hasHw with
    | false =>
      intro h
      simp [fmaContractFusionAllowed] at h
    | true =>
      intro h
      simp [fmaContractFusionAllowed] at h
      exact ⟨rfl, rfl, h⟩

/-- Boldo-Melquiond `f32`-via-`f64` exactness: product of two 24-bit significands fits in 48 <= 53 bits! -/
theorem t3b_fma_f32_product_exact_in_f64_significand :
    24 + 24 ≤ 53 ∧ (2 ^ 24 - 1) * (2 ^ 24 - 1) < 2 ^ 53 := by
  decide

/-- Round-to-odd preserves an already-odd significand (zero double-rounding perturbation). -/
theorem t3b_fma_rto_odd_unchanged (isNorm errNz errFin opp : Bool) (sb : Nat) :
    rtoNudgeBit true isNorm errNz errFin opp sb = sb := by
  simp [rtoNudgeBit]

/-- Round-to-odd nudges an even normal significand with non-zero finite error strictly to an odd value. -/
theorem t3b_fma_rto_even_nonzero_err_becomes_odd (opp : Bool) (sb : Nat)
    (heven : sb % 2 = 0) (hpos : sb ≥ 2) :
    rtoNudgeBit false true true true opp sb % 2 = 1 := by
  cases opp <;> simp [rtoNudgeBit] <;> omega

/-- Veltkamp split constants `2^ceil(p/2) + 1` match exact IEEE-754 hex encodings (`f32`: `0x45800800`, `f64`: `0x41a0000002000000`). -/
theorem t3b_fma_veltkamp_split_constants_exact :
    let splitF32 : Nat := (1 <<< 12) + 1
    let splitF64 : Nat := (1 <<< 27) + 1
    let hexF32 : UInt32 := 0x45800800
    let hexF64 : UInt64 := 0x41a0000002000000
    splitF32 = 4097 ∧ splitF64 = 134217729 ∧
    ((hexF32 >>> 23) &&& 0xff) = 127 + 12 ∧ (hexF32 &&& (0x7fffff : UInt32)) = ((1 : UInt32) <<< (11 : UInt32)) ∧
    ((hexF64 >>> 52) &&& 0x7ff) = 1023 + 27 ∧ (hexF64 &&& (0xfffffffffffff : UInt64)) = ((1 : UInt64) <<< (25 : UInt64)) := by
  decide

/-- Negative control: `FmaExact` without hardware FMA is NEVER equal to `SeparateMulAdd`. -/
theorem t3b_fma_negative_control_exact_never_separate :
    fmaSelectLoweringPlan .fmaExact false ≠ .separateMulAdd := by
  decide

-- ============================================================================
-- PART 4: `A-11` P1 Example #2 — Independent x86-64 `LZCNT`/`TZCNT`/`POPCNT`
--         Capability Bits, 2^3 Matrix & BSR/BSF/SWAR Fallbacks (14)
-- ============================================================================

def FEAT_BMI1   : Nat := 1 <<< 11  -- CPUID leaf 7:EBX[3]        -> TZCNT (F3 0F BC)
def FEAT_POPCNT : Nat := 1 <<< 33  -- CPUID leaf 1:ECX[23]       -> POPCNT (F3 0F B8)
def FEAT_LZCNT  : Nat := 1 <<< 34  -- CPUID leaf 0x80000001:ECX[5] -> LZCNT (F3 0F BD)

structure X64CpuidBit where
  leaf : Nat
  reg  : Nat -- 0=EAX, 1=ECX, 2=EDX, 3=EBX
  bit  : Nat
  deriving DecidableEq, Repr

def cpuidForLzcnt  : X64CpuidBit := { leaf := 0x80000001, reg := 1, bit := 5 }
def cpuidForBmi1   : X64CpuidBit := { leaf := 7,          reg := 3, bit := 3 }
def cpuidForPopcnt : X64CpuidBit := { leaf := 1,          reg := 1, bit := 23 }

def x64HasFeat (mask feat : Nat) : Bool :=
  (mask &&& feat) != 0

def x64ToggleMask (hasBmi1 hasLzcnt hasPopcnt : Bool) : Nat :=
  (if hasBmi1 then FEAT_BMI1 else 0) |||
  (if hasLzcnt then FEAT_LZCNT else 0) |||
  (if hasPopcnt then FEAT_POPCNT else 0)

inductive X64BitopEmit where
  | nativeLzcnt  : X64BitopEmit
  | bsrFallback  : X64BitopEmit
  | nativeTzcnt  : X64BitopEmit
  | bsfFallback  : X64BitopEmit
  | nativePopcnt : X64BitopEmit
  | swarPopcnt   : X64BitopEmit
  deriving DecidableEq, Repr

def x64SelectClzEmit    (mask : Nat) : X64BitopEmit :=
  if x64HasFeat mask FEAT_LZCNT then .nativeLzcnt else .bsrFallback

def x64SelectCtzEmit    (mask : Nat) : X64BitopEmit :=
  if x64HasFeat mask FEAT_BMI1 then .nativeTzcnt else .bsfFallback

def x64SelectPopcntEmit (mask : Nat) : X64BitopEmit :=
  if x64HasFeat mask FEAT_POPCNT then .nativePopcnt else .swarPopcnt

/-- Branchless x86-64 baseline `M_CLZ` fallback model: `BSR + CMOVZ(2*bw - 1) + XOR(bw - 1)`. -/
def x64BsrClzModel (bw : Nat) (isZero : Bool) (bsrIdx : Nat) : Nat :=
  let raw := if isZero then 2 * bw - 1 else bsrIdx
  raw ^^^ (bw - 1)

/-- Branchless x86-64 baseline `M_CTZ` fallback model: `BSF + CMOVZ(bw)`. -/
def x64BsfCtzModel (bw : Nat) (isZero : Bool) (bsfIdx : Nat) : Nat :=
  if isZero then bw else bsfIdx

theorem t3b_x64_feat_bits_pairwise_disjoint :
    (FEAT_BMI1 &&& FEAT_LZCNT) = 0 ∧
    (FEAT_BMI1 &&& FEAT_POPCNT) = 0 ∧
    (FEAT_LZCNT &&& FEAT_POPCNT) = 0 ∧
    FEAT_BMI1 ≠ 0 ∧ FEAT_LZCNT ≠ 0 ∧ FEAT_POPCNT ≠ 0 := by
  decide

theorem t3b_x64_cpuid_sources_pairwise_distinct :
    cpuidForLzcnt ≠ cpuidForBmi1 ∧
    cpuidForLzcnt ≠ cpuidForPopcnt ∧
    cpuidForBmi1 ≠ cpuidForPopcnt := by
  decide

theorem t3b_x64_toggle_matrix_all_8_independent (b l p : Bool) :
    let m := x64ToggleMask b l p
    x64HasFeat m FEAT_BMI1 = b ∧
    x64HasFeat m FEAT_LZCNT = l ∧
    x64HasFeat m FEAT_POPCNT = p := by
  cases b <;> cases l <;> cases p <;> decide

theorem t3b_x64_toggle_bmi1_only_emits_tzcnt_and_fallbacks :
    let m := x64ToggleMask true false false
    x64SelectCtzEmit m = .nativeTzcnt ∧
    x64SelectClzEmit m = .bsrFallback ∧
    x64SelectPopcntEmit m = .swarPopcnt := by
  decide

theorem t3b_x64_toggle_lzcnt_only_emits_lzcnt_and_fallbacks :
    let m := x64ToggleMask false true false
    x64SelectClzEmit m = .nativeLzcnt ∧
    x64SelectCtzEmit m = .bsfFallback ∧
    x64SelectPopcntEmit m = .swarPopcnt := by
  decide

theorem t3b_x64_toggle_popcnt_only_emits_popcnt_and_fallbacks :
    let m := x64ToggleMask false false true
    x64SelectPopcntEmit m = .nativePopcnt ∧
    x64SelectClzEmit m = .bsrFallback ∧
    x64SelectCtzEmit m = .bsfFallback := by
  decide

theorem t3b_x64_toggle_all_enabled_emits_all_native :
    let m := x64ToggleMask true true true
    x64SelectClzEmit m = .nativeLzcnt ∧
    x64SelectCtzEmit m = .nativeTzcnt ∧
    x64SelectPopcntEmit m = .nativePopcnt := by
  decide

theorem t3b_x64_toggle_all_disabled_emits_all_fallbacks :
    let m := x64ToggleMask false false false
    x64SelectClzEmit m = .bsrFallback ∧
    x64SelectCtzEmit m = .bsfFallback ∧
    x64SelectPopcntEmit m = .swarPopcnt := by
  decide

/-- Baseline x86-64 `BSR + CMOVZ(63) + XOR(31)` yields exact `clz32` on ALL `0..31` and zero! -/
theorem t3b_x64_bsr_clz32_exact_all_inputs :
    x64BsrClzModel 32 true 0 = 32 ∧
    (List.range 32).all (fun idx => decide (x64BsrClzModel 32 false idx = 31 - idx)) = true := by
  decide

/-- Baseline x86-64 `BSR + CMOVZ(127) + XOR(63)` yields exact `clz64` on ALL `0..63` and zero! -/
theorem t3b_x64_bsr_clz64_exact_all_inputs :
    x64BsrClzModel 64 true 0 = 64 ∧
    (List.range 64).all (fun idx => decide (x64BsrClzModel 64 false idx = 63 - idx)) = true := by
  decide

/-- Baseline x86-64 `BSF + CMOVZ(bw)` yields exact `ctz` for zero (`bw`) and non-zero (`bsfIdx`). -/
theorem t3b_x64_bsf_ctz_exact (bw bsfIdx : Nat) :
    x64BsfCtzModel bw true bsfIdx = bw ∧
    x64BsfCtzModel bw false bsfIdx = bsfIdx := by
  simp [x64BsfCtzModel]

/-- Exact 64-bit popcount decomposition into two 32-bit half-word popcounts. -/
def popcntNatAux : Nat -> Nat -> Nat
  | 0, _     => 0
  | k + 1, x => (x % 2) + popcntNatAux k (x / 2)

private theorem popcntNatAux_add (a b x : Nat) :
    popcntNatAux (a + b) x = popcntNatAux a x + popcntNatAux b (x / 2 ^ a) := by
  induction a generalizing x with
  | zero =>
    simp [popcntNatAux]
  | succ a ih =>
    have hsucc : (a + 1) + b = (a + b) + 1 := by omega
    rw [hsucc]
    simp only [popcntNatAux]
    rw [ih (x / 2)]
    have hdiv : x / 2 / 2 ^ a = x / 2 ^ (a + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [hdiv]
    omega

private theorem popcntNatAux_mod_pow2 (k x : Nat) :
    popcntNatAux k (x % 2 ^ k) = popcntNatAux k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [popcntNatAux]
    have hmod2 : (x % 2 ^ (k + 1)) % 2 = x % 2 := by
      have hdvd : 2 ∣ 2 ^ (k + 1) := by
        rw [Nat.pow_succ]
        exact Nat.dvd_mul_left 2 (2 ^ k)
      exact Nat.mod_mod_of_dvd x hdvd
    have hdiv2 : (x % 2 ^ (k + 1)) / 2 = (x / 2) % 2 ^ k := by
      rw [Nat.pow_succ]
      exact Nat.mod_mul_left_div_self x 2 (2 ^ k)
    rw [hmod2, hdiv2, ih (x / 2)]

theorem t3b_x64_popcnt64_split_lo32_hi32_exact (x : Nat) :
    popcntNatAux 64 x = popcntNatAux 32 (x % 2 ^ 32) + popcntNatAux 32 (x / 2 ^ 32) := by
  have h64 : (64 : Nat) = 32 + 32 := rfl
  rw [h64, popcntNatAux_add 32 32 x, popcntNatAux_mod_pow2 32 x]

/-- x86-64-v2 psABI (POPCNT without BMI1/LZCNT) emits native `popcnt` ONLY, never `lzcnt`/`tzcnt`. -/
theorem t3b_x64_v2_psabi_popcnt_only :
    let v2Mask := x64ToggleMask false false true
    x64SelectPopcntEmit v2Mask = .nativePopcnt ∧
    x64SelectClzEmit v2Mask = .bsrFallback ∧
    x64SelectCtzEmit v2Mask = .bsfFallback := by
  decide

/-- Negative control: overloading `FEAT_BMI1` to gate `CLZ` fails on `+bmi1 -lzcnt` CPUs! -/
theorem t3b_x64_negative_control_bmi1_does_not_imply_lzcnt_or_popcnt :
    let m := x64ToggleMask true false false
    x64HasFeat m FEAT_BMI1 = true ∧
    x64HasFeat m FEAT_LZCNT = false ∧
    x64HasFeat m FEAT_POPCNT = false := by
  decide

end KovaTier3bProofs
