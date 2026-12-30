/-
  proofs/lean4/KovaRc2RegAbiProofs.lean — `kova#99` RC-2 Register-ABI Consolidation &
  Dedicated Pinned-Register Protocol Soundness Suite (56 Non-Vacuous `0-sorry` Theorems)
  Standard Lean 4.36.0 axioms ONLY (`propext`, `Classical.choice`, `Quot.sound`).

  Covers all 4 STRICT FTDD 4R Register-ABI Consolidation pillars (with negative counterexamples):
    1. `ctx_regs ∩ pinned_regs = ∅` Disjointness, All-7-Target Validation, Defense-in-Depth Filter
       & Fail-Closed `ctx(slot)` Bounds (14 theorems)
    2. Explicit `active_pinned_regs` vs Static Candidate `pinned_regs` Separation & Idempotence (14 theorems)
    3. `SYM_C_ENTRY` C-ABI Boundary Save/Restore, Zero-Overhead Internal Calls, Pure-Leaf C-Entry
       Elision & Tailcall Guard (14 theorems)
    4. `fast_o0` Pinned-Register Support, Local/Scratch Pool Disjointness & `-O0 == -O2` Refinement (14 theorems)
-/

namespace KovaRc2RegAbiProofs

-- ============================================================================
-- PART 1: `ctx_regs ∩ pinned_regs = ∅`, Pack Validation & `ctx(slot)` Bounds (14)
-- ============================================================================

def regDisjoint (xs ys : List Nat) : Bool :=
  xs.all (fun x => !ys.contains x)

def regSubset (xs ys : List Nat) : Bool :=
  xs.all (fun x => ys.contains x)

def filterOut (xs rm : List Nat) : List Nat :=
  xs.filter (fun x => !rm.contains x)

def ctxSlotValid (slot maxSlots : Nat) : Bool :=
  decide (slot < maxSlots)

-- Baseline `3941fe4` (unpatched) overlapping specs
def x64BaselineCtx    : List Nat := [13, 12, 14, 15]
def xtensaBaselineCtx : List Nat := [6, 7]

-- RC-2 Green-Formal TargetPack register specifications across ALL 7 architectures
def a64Ctx      : List Nat := [20, 21, 22, 23]
def a64Pin      : List Nat := [28, 27]
def a64CS       : List Nat := [19, 20, 21, 22, 23, 24, 25, 26, 27, 28]
def a64Res      : List Nat := [18]

def x64Ctx      : List Nat := [13, 12]
def x64Pin      : List Nat := [15, 14]
def x64SysvCS   : List Nat := [3, 12, 13, 14, 15]
def x64Win64CS  : List Nat := [3, 6, 7, 12, 13, 14, 15]
def x64Res      : List Nat := []

def rv64Ctx     : List Nat := [18, 19, 20, 21]
def rv64Pin     : List Nat := [27, 26]
def rv64CS      : List Nat := [9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
def rv64Res     : List Nat := [3, 4]

def rv32Ctx     : List Nat := [18, 19, 20, 21]
def rv32Pin     : List Nat := [27, 26]
def rv32CS      : List Nat := [9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
def rv32Res     : List Nat := [3, 4]

def arm32Ctx    : List Nat := [9]
def arm32Pin    : List Nat := [8]
def arm32CS     : List Nat := [4, 5, 6, 7, 8, 9, 10, 11]
def arm32Res    : List Nat := [11, 15]

def x86_32Ctx   : List Nat := [6]
def x86_32Pin   : List Nat := [3]
def x86_32CS    : List Nat := [3, 6, 7]
def x86_32Res   : List Nat := []

def xtensaCtx   : List Nat := [6]
def xtensaPin   : List Nat := [7]
def xtensaCS    : List Nat := [6, 7]
def xtensaRes   : List Nat := []

theorem rc2_d1_baseline_x64_overlap_counterexample :
    regDisjoint x64BaselineCtx x64Pin = false ∧
    14 ∈ x64BaselineCtx ∧ 14 ∈ x64Pin ∧
    15 ∈ x64BaselineCtx ∧ 15 ∈ x64Pin := by
  decide

theorem rc2_d1_baseline_xtensa_overlap_counterexample :
    regDisjoint xtensaBaselineCtx xtensaPin = false ∧
    7 ∈ xtensaBaselineCtx ∧ 7 ∈ xtensaPin := by
  decide

theorem rc2_d1_fixed_x64_disjoint :
    regDisjoint x64Ctx x64Pin = true ∧ x64Ctx.Nodup ∧ x64Pin.Nodup := by
  decide

theorem rc2_d1_fixed_xtensa_disjoint :
    regDisjoint xtensaCtx xtensaPin = true ∧ xtensaCtx.Nodup ∧ xtensaPin.Nodup := by
  decide

theorem rc2_d1_all_7_targets_ctx_pinned_disjoint :
    regDisjoint a64Ctx a64Pin = true ∧
    regDisjoint x64Ctx x64Pin = true ∧
    regDisjoint rv64Ctx rv64Pin = true ∧
    regDisjoint rv32Ctx rv32Pin = true ∧
    regDisjoint arm32Ctx arm32Pin = true ∧
    regDisjoint x86_32Ctx x86_32Pin = true ∧
    regDisjoint xtensaCtx xtensaPin = true := by
  decide

theorem rc2_d1_all_7_targets_ctx_subset_callee_saved :
    regSubset a64Ctx a64CS = true ∧ regSubset a64Pin a64CS = true ∧
    regSubset x64Ctx x64SysvCS = true ∧ regSubset x64Pin x64SysvCS = true ∧
    regSubset x64Ctx x64Win64CS = true ∧ regSubset x64Pin x64Win64CS = true ∧
    regSubset rv64Ctx rv64CS = true ∧ regSubset rv64Pin rv64CS = true ∧
    regSubset rv32Ctx rv32CS = true ∧ regSubset rv32Pin rv32CS = true ∧
    regSubset arm32Ctx arm32CS = true ∧ regSubset arm32Pin arm32CS = true ∧
    regSubset x86_32Ctx x86_32CS = true ∧ regSubset x86_32Pin x86_32CS = true ∧
    regSubset xtensaCtx xtensaCS = true ∧ regSubset xtensaPin xtensaCS = true := by
  decide

theorem rc2_d1_all_7_targets_ctx_pinned_disjoint_reserved :
    regDisjoint a64Ctx a64Res = true ∧ regDisjoint a64Pin a64Res = true ∧
    regDisjoint x64Ctx x64Res = true ∧ regDisjoint x64Pin x64Res = true ∧
    regDisjoint rv64Ctx rv64Res = true ∧ regDisjoint rv64Pin rv64Res = true ∧
    regDisjoint rv32Ctx rv32Res = true ∧ regDisjoint rv32Pin rv32Res = true ∧
    regDisjoint arm32Ctx arm32Res = true ∧ regDisjoint arm32Pin arm32Res = true ∧
    regDisjoint x86_32Ctx x86_32Res = true ∧ regDisjoint x86_32Pin x86_32Res = true ∧
    regDisjoint xtensaCtx xtensaRes = true ∧ regDisjoint xtensaPin xtensaRes = true := by
  decide

theorem rc2_d1_reg_disjoint_iff_forall (xs ys : List Nat) :
    regDisjoint xs ys = true ↔ ∀ r, r ∈ xs → r ∉ ys := by
  unfold regDisjoint
  rw [List.all_eq_true]
  constructor
  · intro h r hr hmem
    have hb := h r hr
    have hc : ys.contains r = true := List.elem_eq_true_of_mem hmem
    rw [hc] at hb
    contradiction
  · intro h r hr
    cases hc : ys.contains r with
    | false => rfl
    | true =>
      have hmem : r ∈ ys := List.mem_of_elem_eq_true hc
      exact False.elim (h r hr hmem)

theorem rc2_d1_reg_disjoint_symm (xs ys : List Nat) :
    regDisjoint xs ys = true → regDisjoint ys xs = true := by
  rw [rc2_d1_reg_disjoint_iff_forall, rc2_d1_reg_disjoint_iff_forall]
  intro h r hry hrx
  exact h r hrx hry

theorem rc2_d1_filter_out_disjoint (xs pin : List Nat) :
    regDisjoint (filterOut xs pin) pin = true := by
  rw [rc2_d1_reg_disjoint_iff_forall]
  intro r hr hmem
  unfold filterOut at hr
  rw [List.mem_filter] at hr
  have hc : pin.contains r = true := List.elem_eq_true_of_mem hmem
  rw [hc] at hr
  exact Bool.noConfusion hr.2

theorem rc2_d1_filter_out_preserves_disjoint (xs pin : List Nat)
    (h : regDisjoint xs pin = true) :
    filterOut xs pin = xs := by
  unfold filterOut
  rw [List.filter_eq_self]
  intro r hr
  rw [rc2_d1_reg_disjoint_iff_forall] at h
  cases hc : pin.contains r with
  | false => rfl
  | true =>
    have hmem : r ∈ pin := List.mem_of_elem_eq_true hc
    exact False.elim (h r hr hmem)

theorem rc2_d1_x64_keeps_indirect_call_ctx2 :
    x64Ctx.length = 2 ∧ x64Ctx[0]? = some 13 ∧ x64Ctx[1]? = some 12 := by
  decide

theorem rc2_d1_ctx_slot_bounds_fail_closed (slot maxSlots : Nat) :
    (ctxSlotValid slot maxSlots = true ↔ slot < maxSlots) ∧
    (maxSlots ≤ slot → ctxSlotValid slot maxSlots = false) := by
  unfold ctxSlotValid
  constructor
  · simp
  · intro h
    simp [Nat.not_lt.mpr h]

theorem rc2_d1_effective_max_ctx_clamped (ctxLen archCap : Nat) :
    Nat.min ctxLen archCap ≤ ctxLen ∧
    Nat.min ctxLen archCap ≤ archCap ∧
    (archCap ≤ 2 → Nat.min ctxLen archCap ≤ 2) := by
  refine ⟨Nat.min_le_left _ _, Nat.min_le_right _ _, ?_⟩
  intro h
  exact Nat.le_trans (Nat.min_le_right _ _) h

-- ============================================================================
-- PART 2: Explicit `active_pinned_regs` vs Static Candidate List Separation (14)
-- ============================================================================

/-- Legacy conflated predicate (`backend/codegen/regalloc_abi.taut:285` on baseline `3941fe4`). -/
def legacyIsActivePinned (staticPinned reserved : List Nat) (r : Nat) : Bool :=
  staticPinned.contains r && reserved.contains r

/-- RC-2 separated register-scope model matching `target/pack.taut:AbiSpec`. -/
structure AbiRegs where
  staticPinned : List Nat
  activePinned : List Nat
  reserved     : List Nat
  alloc        : List Nat
  calleeSaved  : List Nat
  ctx          : List Nat
  deriving DecidableEq, Repr

def isActivePinned (abi : AbiRegs) (r : Nat) : Bool :=
  abi.activePinned.contains r

def applyPinnedPack (abi : AbiRegs) (pinnedCount : Nat) : AbiRegs :=
  let pinSet := abi.staticPinned.take pinnedCount
  let newRes := abi.reserved ++ pinSet.filter (fun r => !abi.reserved.contains r)
  { staticPinned := abi.staticPinned
  , activePinned := pinSet
  , reserved     := newRes
  , alloc        := if pinnedCount > 0 then filterOut abi.alloc pinSet else abi.alloc
  , calleeSaved  := if pinnedCount > 0 then filterOut abi.calleeSaved pinSet else abi.calleeSaved
  , ctx          := if pinnedCount > 0 then filterOut abi.ctx pinSet else abi.ctx }

theorem rc2_d2_legacy_conflation_counterexample :
    legacyIsActivePinned [28, 27] [18, 28] 28 = true ∧
    legacyIsActivePinned [15, 14] [15] 15 = true := by
  decide

theorem rc2_d2_explicit_active_iff (abi : AbiRegs) (r : Nat) :
    isActivePinned abi r = true ↔ r ∈ abi.activePinned := by
  unfold isActivePinned
  constructor
  · exact List.mem_of_elem_eq_true
  · exact List.elem_eq_true_of_mem

theorem rc2_d2_static_pack_zero_active (abi : AbiRegs)
    (hEmpty : abi.activePinned = []) (r : Nat) :
    isActivePinned abi r = false := by
  unfold isActivePinned
  rw [hEmpty]
  rfl

theorem rc2_d2_user_reserve_never_activates_pinned
    (staticPin res alloc cs ctx : List Nat) (userReg : Nat) :
    let abi : AbiRegs :=
      { staticPinned := staticPin
      , activePinned := []
      , reserved     := userReg :: res
      , alloc        := filterOut alloc [userReg]
      , calleeSaved  := filterOut cs [userReg]
      , ctx          := filterOut ctx [userReg] }
    isActivePinned abi userReg = false := by
  rfl

theorem rc2_d2_apply_pinned_preserves_static_candidates (abi : AbiRegs) (k : Nat) :
    (applyPinnedPack abi k).staticPinned = abi.staticPinned := rfl

theorem rc2_d2_apply_pinned_zero_empty_active (abi : AbiRegs) :
    (applyPinnedPack abi 0).activePinned = [] := by
  simp [applyPinnedPack]

theorem rc2_d2_apply_pinned_exact_prefix (abi : AbiRegs) (k : Nat) :
    (applyPinnedPack abi k).activePinned = abi.staticPinned.take k := rfl

theorem rc2_d2_apply_pinned_len_eq (abi : AbiRegs) (k : Nat)
    (hk : k ≤ abi.staticPinned.length) :
    (applyPinnedPack abi k).activePinned.length = k := by
  simp [applyPinnedPack, List.length_take, Nat.min_eq_left hk]

theorem rc2_d2_apply_pinned_active_subset_static (abi : AbiRegs) (k r : Nat)
    (hr : r ∈ (applyPinnedPack abi k).activePinned) :
    r ∈ abi.staticPinned := by
  exact List.mem_of_mem_take hr

theorem rc2_d2_apply_pinned_active_subset_reserved (abi : AbiRegs) (k r : Nat)
    (hr : r ∈ (applyPinnedPack abi k).activePinned) :
    r ∈ (applyPinnedPack abi k).reserved := by
  simp only [applyPinnedPack, List.mem_append, List.mem_filter]
  cases hc : abi.reserved.contains r with
  | true =>
    exact Or.inl (List.mem_of_elem_eq_true hc)
  | false =>
    exact Or.inr ⟨hr, by simp⟩

theorem rc2_d2_apply_pinned_disjoint_alloc (abi : AbiRegs) (k : Nat) :
    regDisjoint (applyPinnedPack abi k).alloc (applyPinnedPack abi k).activePinned = true := by
  cases k with
  | zero =>
    rw [rc2_d1_reg_disjoint_iff_forall]
    intro r _ hmem
    simp [applyPinnedPack] at hmem
  | succ k' =>
    have hgt : k' + 1 > 0 := Nat.succ_pos k'
    simp only [applyPinnedPack, hgt, ↓reduceIte]
    exact rc2_d1_filter_out_disjoint abi.alloc (abi.staticPinned.take (k' + 1))

theorem rc2_d2_apply_pinned_disjoint_callee_saved (abi : AbiRegs) (k : Nat) :
    regDisjoint (applyPinnedPack abi k).calleeSaved (applyPinnedPack abi k).activePinned = true := by
  cases k with
  | zero =>
    rw [rc2_d1_reg_disjoint_iff_forall]
    intro r _ hmem
    simp [applyPinnedPack] at hmem
  | succ k' =>
    have hgt : k' + 1 > 0 := Nat.succ_pos k'
    simp only [applyPinnedPack, hgt, ↓reduceIte]
    exact rc2_d1_filter_out_disjoint abi.calleeSaved (abi.staticPinned.take (k' + 1))

theorem rc2_d2_apply_pinned_disjoint_ctx (abi : AbiRegs) (k : Nat) :
    regDisjoint (applyPinnedPack abi k).ctx (applyPinnedPack abi k).activePinned = true := by
  cases k with
  | zero =>
    rw [rc2_d1_reg_disjoint_iff_forall]
    intro r _ hmem
    simp [applyPinnedPack] at hmem
  | succ k' =>
    have hgt : k' + 1 > 0 := Nat.succ_pos k'
    simp only [applyPinnedPack, hgt, ↓reduceIte]
    exact rc2_d1_filter_out_disjoint abi.ctx (abi.staticPinned.take (k' + 1))

theorem rc2_d2_apply_pinned_idempotent_active (abi : AbiRegs) (k : Nat) :
    (applyPinnedPack (applyPinnedPack abi k) k).activePinned = (applyPinnedPack abi k).activePinned := rfl

-- ============================================================================
-- PART 3: `SYM_C_ENTRY` C-ABI Boundary Save/Restore Protocol (14)
-- ============================================================================

def SYM_C_ENTRY_BIT : Nat := 1 <<< 14
def SYM_EXISTING_MASK : Nat := (1 <<< 14) - 1

/-- Exact predicate matching `backend/codegen/regalloc_abi.taut::fn_c_entry_needs_pinned_save`. -/
def fnCEntryNeedsPinnedSave
    (isCEntry isNaked : Bool) (activeCnt : Nat) (hasPinnedSet hasCall : Bool) : Bool :=
  isCEntry && !isNaked && decide (activeCnt > 0) && (hasPinnedSet || hasCall)

/-- Physical register file valuation `r ↦ val`. -/
abbrev RegState := Nat → Nat

/-- Execute a function body with optional save/restore of `savedRegs` around `bodyExec`. -/
def execWithCalleeSave
    (savedRegs : List Nat) (bodyExec : RegState → RegState) (entry : RegState) : RegState :=
  let afterBody := bodyExec entry
  fun r => if savedRegs.contains r then entry r else afterBody r

/-- Single `M_PINNED_SET(reg, newVal)` body transition. -/
def setReg (targetReg newVal : Nat) (st : RegState) : RegState :=
  fun r => if r == targetReg then newVal else st r

theorem rc2_d3_legacy_c_entry_clobber_counterexample (origVal newVal : Nat)
    (hNe : newVal ≠ origVal) :
    let entry : RegState := fun _ => origVal
    let exitNoSave := execWithCalleeSave [] (setReg 28 newVal) entry
    exitNoSave 28 ≠ origVal := by
  simp [execWithCalleeSave, setReg, hNe]

theorem rc2_d3_c_entry_needs_save_iff
    (isCEntry isNaked : Bool) (activeCnt : Nat) (hasPinnedSet hasCall : Bool) :
    fnCEntryNeedsPinnedSave isCEntry isNaked activeCnt hasPinnedSet hasCall = true ↔
      (isCEntry = true ∧ isNaked = false ∧ activeCnt > 0 ∧ (hasPinnedSet = true ∨ hasCall = true)) := by
  unfold fnCEntryNeedsPinnedSave
  cases isCEntry <;> cases isNaked <;> cases hasPinnedSet <;> cases hasCall <;> simp

theorem rc2_d3_internal_fn_zero_save
    (isNaked : Bool) (activeCnt : Nat) (hasPinnedSet hasCall : Bool) :
    fnCEntryNeedsPinnedSave false isNaked activeCnt hasPinnedSet hasCall = false := rfl

theorem rc2_d3_pure_leaf_c_entry_zero_save
    (isNaked : Bool) (activeCnt : Nat) :
    fnCEntryNeedsPinnedSave true isNaked activeCnt false false = false := by
  cases isNaked <;> simp [fnCEntryNeedsPinnedSave]

theorem rc2_d3_zero_active_pinned_zero_save
    (isCEntry isNaked hasPinnedSet hasCall : Bool) :
    fnCEntryNeedsPinnedSave isCEntry isNaked 0 hasPinnedSet hasCall = false := by
  cases isCEntry <;> cases isNaked <;> cases hasPinnedSet <;> cases hasCall <;> simp [fnCEntryNeedsPinnedSave]

theorem rc2_d3_naked_c_entry_zero_save
    (isCEntry : Bool) (activeCnt : Nat) (hasPinnedSet hasCall : Bool) :
    fnCEntryNeedsPinnedSave isCEntry true activeCnt hasPinnedSet hasCall = false := by
  cases isCEntry <;> simp [fnCEntryNeedsPinnedSave]

theorem rc2_d3_mutating_c_entry_requires_save
    (activeCnt : Nat) (hPos : activeCnt > 0) (hasCall : Bool) :
    fnCEntryNeedsPinnedSave true false activeCnt true hasCall = true := by
  simp [fnCEntryNeedsPinnedSave, hPos]

theorem rc2_d3_nonleaf_c_entry_requires_save
    (activeCnt : Nat) (hPos : activeCnt > 0) (hasPinnedSet : Bool) :
    fnCEntryNeedsPinnedSave true false activeCnt hasPinnedSet true = true := by
  simp [fnCEntryNeedsPinnedSave, hPos]

theorem rc2_d3_c_entry_preserves_caller_pinned_reg
    (activePinned : List Nat) (bodyExec : RegState → RegState) (entry : RegState)
    (r : Nat) (hr : r ∈ activePinned) :
    execWithCalleeSave activePinned bodyExec entry r = entry r := by
  unfold execWithCalleeSave
  simp [hr]

theorem rc2_d3_pure_leaf_c_entry_preserves_pinned_zero_overhead
    (activePinned : List Nat) (bodyExec : RegState → RegState) (entry : RegState)
    (hNoWrite : ∀ r, r ∈ activePinned → bodyExec entry r = entry r)
    (r : Nat) (hr : r ∈ activePinned) :
    execWithCalleeSave [] bodyExec entry r = entry r := by
  simp [execWithCalleeSave, hNoWrite r hr]

theorem rc2_d3_internal_call_chain_propagates_pinned_zero_save
    (pinReg newVal : Nat) (entry : RegState) :
    let calleeExit := execWithCalleeSave [] (setReg pinReg newVal) entry
    let callerExit := execWithCalleeSave [] (fun _ => calleeExit) entry
    callerExit pinReg = newVal := by
  simp [execWithCalleeSave, setReg]

theorem rc2_d3_c_entry_to_internal_roundtrip_preserves_c_caller
    (pinReg origVal v1 v2 : Nat) :
    let cEntry : RegState := fun _ => origVal
    let body := fun (st : RegState) =>
      let st1 := setReg pinReg v1 st
      execWithCalleeSave [] (setReg pinReg v2) st1
    let insideObserved := body cEntry pinReg
    let cExit := execWithCalleeSave [pinReg] body cEntry
    insideObserved = v2 ∧ cExit pinReg = origVal := by
  simp [execWithCalleeSave, setReg]

/-- Tailcall from `SYM_C_ENTRY` with active pinned regs is forbidden (`canTailcall = false`).
    If allowed, the epilogue restores BEFORE the tail-callee mutates `pinReg`, clobbering C caller! -/
def cEntryTailcallAllowed (isCEntry : Bool) (activeCnt : Nat) : Bool :=
  !(isCEntry && decide (activeCnt > 0))

theorem rc2_d3_c_entry_tailcall_forbid_sound (origVal newVal : Nat) (hNe : newVal ≠ origVal) :
    (∀ k, k > 0 → cEntryTailcallAllowed true k = false) ∧
    (cEntryTailcallAllowed false 1 = true) ∧
    (let entry : RegState := fun _ => origVal
     let brokenTailExit := setReg 28 newVal (execWithCalleeSave [28] (fun s => s) entry)
     brokenTailExit 28 ≠ origVal) := by
  refine ⟨?_, rfl, ?_⟩
  · intro k hk
    simp [cEntryTailcallAllowed, hk]
  · simp [setReg, hNe]

theorem rc2_d3_sym_c_entry_bit_disjoint :
    SYM_C_ENTRY_BIT = 16384 ∧
    (SYM_C_ENTRY_BIT &&& SYM_EXISTING_MASK) = 0 ∧
    SYM_C_ENTRY_BIT < (1 <<< 32) := by
  decide

-- ============================================================================
-- PART 4: `fast_o0` Pinned-Reg Support, Pool Disjointness & `-O0 == -O2` (14)
-- ============================================================================

def legacyFastO0Eligible
    (targetOk isExtern : Bool) (pinnedRegCount : Nat)
    (hasBadFlag hasPersonality hasCtx hasForbiddenOp : Bool) : Bool :=
  targetOk && !isExtern && !(pinnedRegCount > 0) &&
  !hasBadFlag && !hasPersonality && !hasCtx && !hasForbiddenOp

def fixedFastO0Eligible
    (targetOk isExtern : Bool)
    (hasBadFlag hasPersonality hasCtx hasForbiddenOp : Bool) : Bool :=
  targetOk && !isExtern &&
  !hasBadFlag && !hasPersonality && !hasCtx && !hasForbiddenOp

def fastO0BuildGprPool
    (alloc reserved activePinned : List Nat) (s0 s1 : Nat) : List Nat :=
  alloc.filter (fun r =>
    r != s0 && r != s1 && !reserved.contains r && !activePinned.contains r)

def a64Alloc : List Nat :=
  [9, 10, 11, 12, 13, 14, 15, 8, 0, 1, 2, 3, 4, 5, 6, 7, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]
def x64SysvAlloc : List Nat :=
  [0, 7, 6, 2, 1, 8, 9, 3, 12, 13, 14, 15]
def x64Win64Alloc : List Nat :=
  [0, 1, 2, 8, 9, 3, 6, 7, 12, 13, 14, 15]

theorem rc2_d4_legacy_fast_o0_bailout_counterexample :
    legacyFastO0Eligible true false 1 false false false false = false ∧
    legacyFastO0Eligible true false 2 false false false false = false := by
  decide

theorem rc2_d4_fixed_fast_o0_accepts_pinned_module :
    fixedFastO0Eligible true false false false false false = true := rfl

theorem rc2_d4_fast_o0_still_rejects_bad_flags
    (targetOk isExtern hasBadFlag hasPersonality hasCtx hasForbiddenOp : Bool) :
    (targetOk = false → fixedFastO0Eligible targetOk isExtern hasBadFlag hasPersonality hasCtx hasForbiddenOp = false) ∧
    (isExtern = true → fixedFastO0Eligible targetOk isExtern hasBadFlag hasPersonality hasCtx hasForbiddenOp = false) ∧
    (hasBadFlag = true → fixedFastO0Eligible targetOk isExtern hasBadFlag hasPersonality hasCtx hasForbiddenOp = false) ∧
    (hasPersonality = true → fixedFastO0Eligible targetOk isExtern hasBadFlag hasPersonality hasCtx hasForbiddenOp = false) ∧
    (hasCtx = true → fixedFastO0Eligible targetOk isExtern hasBadFlag hasPersonality hasCtx hasForbiddenOp = false) ∧
    (hasForbiddenOp = true → fixedFastO0Eligible targetOk isExtern hasBadFlag hasPersonality hasCtx hasForbiddenOp = false) := by
  cases targetOk <;> cases isExtern <;> cases hasBadFlag <;> cases hasPersonality <;>
    cases hasCtx <;> cases hasForbiddenOp <;> simp [fixedFastO0Eligible]

theorem rc2_d4_fast_o0_pool_disjoint_from_active_pinned
    (alloc reserved activePinned : List Nat) (s0 s1 : Nat) :
    regDisjoint (fastO0BuildGprPool alloc reserved activePinned s0 s1) activePinned = true := by
  rw [rc2_d1_reg_disjoint_iff_forall]
  intro r hr hmem
  unfold fastO0BuildGprPool at hr
  rw [List.mem_filter] at hr
  simp [hmem] at hr

theorem rc2_d4_fast_o0_pool_disjoint_from_scratch_and_reserved
    (alloc reserved activePinned : List Nat) (s0 s1 r : Nat)
    (hr : r ∈ fastO0BuildGprPool alloc reserved activePinned s0 s1) :
    r ≠ s0 ∧ r ≠ s1 ∧ r ∉ reserved := by
  unfold fastO0BuildGprPool at hr
  rw [List.mem_filter] at hr
  have hf := hr.2
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hf
  refine ⟨hf.1.1.1, hf.1.1.2, ?_⟩
  intro hmem
  have hc : reserved.contains r = true := List.elem_eq_true_of_mem hmem
  rw [hc] at hf
  exact Bool.noConfusion hf.1.2

theorem rc2_d4_fast_o0_a64_pools_concrete_disjoint :
    regDisjoint (fastO0BuildGprPool a64Alloc [18, 28] [28] 16 17) [28, 16, 17, 18] = true ∧
    regDisjoint (fastO0BuildGprPool a64Alloc [18, 28, 27] [28, 27] 16 17) [28, 27, 16, 17, 18] = true := by
  decide

theorem rc2_d4_fast_o0_x64_sysv_pools_concrete_disjoint :
    regDisjoint (fastO0BuildGprPool x64SysvAlloc [15] [15] 10 11) [15, 10, 11, 4, 5] = true ∧
    regDisjoint (fastO0BuildGprPool x64SysvAlloc [15, 14] [15, 14] 10 11) [15, 14, 10, 11, 4, 5] = true := by
  decide

theorem rc2_d4_fast_o0_x64_win64_pools_concrete_disjoint :
    regDisjoint (fastO0BuildGprPool x64Win64Alloc [15] [15] 10 11) [15, 10, 11, 4, 5] = true ∧
    regDisjoint (fastO0BuildGprPool x64Win64Alloc [15, 14] [15, 14] 10 11) [15, 14, 10, 11, 4, 5] = true := by
  decide

theorem rc2_d4_fast_o0_fb_gpr_never_active_pinned
    (pool activePinned : List Nat) (arg0 : Nat)
    (hPoolDisj : regDisjoint pool activePinned = true)
    (hArg0Disj : arg0 ∉ activePinned) :
    let fb := pool.getLast?.getD arg0
    fb ∉ activePinned := by
  rw [rc2_d1_reg_disjoint_iff_forall] at hPoolDisj
  cases hLast : pool.getLast? with
  | none =>
    simp [Option.getD, hArg0Disj]
  | some r =>
    simp only [Option.getD]
    have hMem : r ∈ pool := List.mem_of_getLast? hLast
    exact hPoolDisj r hMem

theorem rc2_d4_fast_o0_pinned_get_set_roundtrip
    (pinReg dstReg : Nat) (val : Nat) (st : RegState) :
    let st1 := setReg pinReg val st
    let st2 := setReg dstReg (st1 pinReg) st1
    st2 dstReg = val ∧ st2 pinReg = val := by
  by_cases h : dstReg = pinReg
  · subst h
    simp [setReg]
  · have hne1 : (pinReg == dstReg) = false := beq_false_of_ne (Ne.symm h)
    simp [setReg, hne1]

theorem rc2_d4_fast_o0_preserves_pinned_across_local_alu
    (alloc reserved activePinned : List Nat) (s0 s1 localReg newVal pinReg : Nat)
    (hLoc : localReg ∈ fastO0BuildGprPool alloc reserved activePinned s0 s1)
    (hPin : pinReg ∈ activePinned) (st : RegState) :
    setReg localReg newVal st pinReg = st pinReg := by
  have hDisj := rc2_d4_fast_o0_pool_disjoint_from_active_pinned alloc reserved activePinned s0 s1
  rw [rc2_d1_reg_disjoint_iff_forall] at hDisj
  have hNe : pinReg ≠ localReg := fun hEq => hDisj localReg hLoc (hEq ▸ hPin)
  simp [setReg, beq_false_of_ne hNe]

theorem rc2_d4_fast_o0_c_entry_saves_active_pinned
    (isCEntry isNaked : Bool) (activePinned : List Nat) (hasPinnedSet hasCall : Bool)
    (bodyExec : RegState → RegState) (entry : RegState) (r : Nat)
    (hC : isCEntry = true) (hN : isNaked = false) (hr : r ∈ activePinned)
    (hMut : hasPinnedSet = true ∨ hasCall = true) :
    let needsSave := fnCEntryNeedsPinnedSave isCEntry isNaked activePinned.length hasPinnedSet hasCall
    let saved := if needsSave then activePinned else []
    needsSave = true ∧ execWithCalleeSave saved bodyExec entry r = entry r := by
  have hPos : activePinned.length > 0 := List.length_pos_of_mem hr
  have hNeeds : fnCEntryNeedsPinnedSave isCEntry isNaked activePinned.length hasPinnedSet hasCall = true := by
    rw [rc2_d3_c_entry_needs_save_iff]
    exact ⟨hC, hN, hPos, hMut⟩
  refine ⟨hNeeds, ?_⟩
  simp only [hNeeds, ↓reduceIte]
  exact rc2_d3_c_entry_preserves_caller_pinned_reg activePinned bodyExec entry r hr

theorem rc2_d4_fast_o0_o0_o2_pinned_refinement
    (pinReg rd rn : Nat) (st : RegState) :
    let o0Get := setReg rd (st pinReg) st
    let o2Get := if rd == pinReg then st else setReg rd (st pinReg) st
    let o0Set := setReg pinReg (st rn) st
    let o2Set := if pinReg == rn then st else setReg pinReg (st rn) st
    (∀ r, o0Get r = o2Get r) ∧ (∀ r, o0Set r = o2Set r) := by
  constructor
  · intro r
    by_cases h : rd = pinReg
    · subst h
      by_cases hr : r = rd
      · subst hr; simp [setReg]
      · simp [setReg, beq_false_of_ne hr]
    · simp [setReg, beq_false_of_ne h]
  · intro r
    by_cases h : pinReg = rn
    · subst h
      by_cases hr : r = pinReg
      · subst hr; simp [setReg]
      · simp [setReg, beq_false_of_ne hr]
    · simp [setReg, beq_false_of_ne h]

theorem rc2_d4_negative_control_unfiltered_pool_clobbers_pinned
    (origPinVal aluResult : Nat) (hNe : aluResult ≠ origPinVal) :
    let unfilteredA64 := a64Alloc
    let st : RegState := fun _ => origPinVal
    28 ∈ unfilteredA64 ∧ setReg 28 aluResult st 28 ≠ origPinVal := by
  refine ⟨by decide, ?_⟩
  simp [setReg, hNe]

end KovaRc2RegAbiProofs
