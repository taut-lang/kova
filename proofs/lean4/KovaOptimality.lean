/-
  proofs/lean4/KovaOptimality.lean — Mechanical Lean 4 Optimality & ISA Equivalence Theorems
  (Phase 4.1: 0 `sorry`, 0 `native_decide`, 0 `bv_decide`, standard axioms only:
   `propext`, `Classical.choice`, `Quot.sound`)

  Contents:
    1. `kova_par_move_lower_bound_m_plus_c`   — Any single-dest `MOV` sequentialization of a functional
       register map with `m` non-trivial edges and `c` disjoint pure cycles requires `≥ m + c` moves.
    2. `kova_cc_two_caller_swap_min_3ab`      — Two-caller `(r0, r1)`@`a` vs `(r1, r0)`@`b` calling-convention
       move lower bound `≥ 3 * min(a, b)` over ALL injective assignments `σ`, plus exact attainment.
    3. `kova_cc_bipartite_assign_lower_bound` — General `k`-arg multi-callsite weighted histogram
       decomposition and bipartite assignment lower bound `∑ (W - max_r W_{i,r}) ≤ totalMismatchCost ≤ totalParCost`.
    4. `a64_bic_orn_eon_bv64_equiv` & `_bv32_equiv` — Bit-exact 64b/32b AArch64 `BIC`/`ORN`/`EON` equivalence.
    5. `a64_subs_cmp_sub_bv64_equiv` & `_bv32_equiv` — Bit-exact AArch64 `cmp + sub -> subs` value & NZCV equivalence.
    6. `post_ra_copy_reorder_equiv`           — Soundness of post-RA local copy reorder for arbitrary-length
       independent intervening move sequences.
-/

namespace KovaOptimality

-- =========================================================================
-- 0. Shared Machine-Move Model & Finite Counting Lemmas
-- =========================================================================

structure MovInst where
  dst : Nat
  src : Nat
  deriving DecidableEq

abbrev RegState := Nat → Nat

def stepMov (st : RegState) (inst : MovInst) : RegState :=
  fun r => if r = inst.dst then st inst.src else st r

def execMovs (st : RegState) (prog : List MovInst) : RegState :=
  prog.foldl stepMov st

def instAt (prog : List MovInst) (t : Fin prog.length) : MovInst :=
  prog[t.val]

theorem execMovs_nil (st : RegState) : execMovs st [] = st := rfl

theorem execMovs_cons (st : RegState) (i : MovInst) (is : List MovInst) :
    execMovs st (i :: is) = execMovs (stepMov st i) is := rfl

theorem execMovs_append (st : RegState) (p1 p2 : List MovInst) :
    execMovs st (p1 ++ p2) = execMovs (execMovs st p1) p2 := by
  induction p1 generalizing st with
  | nil => rfl
  | cons x xs ih =>
    simp [execMovs, List.foldl_cons]

def stateAt (prog : List MovInst) (t : Nat) : RegState :=
  execMovs id (prog.take t)

theorem stateAt_zero (prog : List MovInst) : stateAt prog 0 = id := rfl

theorem stateAt_length (prog : List MovInst) : stateAt prog prog.length = execMovs id prog := by
  simp [stateAt]

theorem stateAt_succ (prog : List MovInst) (t : Nat) (ht : t < prog.length) :
    stateAt prog (t + 1) = stepMov (stateAt prog t) prog[t] := by
  unfold stateAt
  rw [List.take_succ_eq_append_getElem ht, execMovs_append]
  rfl

/-- Value preservation: if value `v` is absent from ALL registers at step `t`,
    no subsequent sequence of `MOV` instructions can ever synthesize `v`. -/
theorem absent_value_preserved (st : RegState) (p : List MovInst) (v : Nat)
    (h_abs : ∀ r, st r ≠ v) : ∀ r, execMovs st p r ≠ v := by
  induction p generalizing st with
  | nil => exact h_abs
  | cons inst rest ih =>
    apply ih
    intro r
    unfold stepMov
    split
    · exact h_abs inst.src
    · exact h_abs r

theorem stateAt_absent_forward (prog : List MovInst) (t t' v : Nat)
    (hle : t ≤ t') (h_abs : ∀ r, stateAt prog t r ≠ v) :
    ∀ r, stateAt prog t' r ≠ v := by
  have htake : prog.take t' = prog.take t ++ (prog.drop t).take (t' - t) := by
    have h1 := List.take_add (l := prog) (i := t) (j := t' - t)
    have hsum : t + (t' - t) = t' := by omega
    rw [hsum] at h1
    exact h1
  intro r
  unfold stateAt
  rw [htake, execMovs_append]
  exact absent_value_preserved (stateAt prog t) _ v h_abs r

/-- If `st` at time `t` holds `v` in register `r`, and `r` did not hold `v` at time `0`,
    there exists a step `k < t` that writes `r` with `stateAt prog k prog[k].src = v`. -/
theorem exists_write_of_val_change (prog : List MovInst) (t r v : Nat)
    (ht : t ≤ prog.length) (h0 : stateAt prog 0 r ≠ v) (htv : stateAt prog t r = v) :
    ∃ k : Nat, ∃ hk : k < t,
      (prog[k]'(Nat.lt_of_lt_of_le hk ht)).dst = r ∧
      stateAt prog k (prog[k]'(Nat.lt_of_lt_of_le hk ht)).src = v := by
  induction t with
  | zero => exact absurd htv h0
  | succ t ih =>
    have ht_lt : t < prog.length := Nat.lt_of_succ_le ht
    rw [stateAt_succ prog t ht_lt] at htv
    unfold stepMov at htv
    by_cases hdst : r = prog[t].dst
    · simp only [hdst, ↓reduceIte] at htv
      exact ⟨t, Nat.lt_succ_self t, hdst.symm, htv⟩
    · simp only [hdst, ↓reduceIte] at htv
      obtain ⟨k, hk, hkd, hkv⟩ := ih (Nat.le_of_lt ht_lt) htv
      exact ⟨k, Nat.lt_succ_of_lt hk, hkd, hkv⟩

/-- If no step in `[lo, hi)` writes register `r`, then `stateAt prog hi r = stateAt prog lo r`. -/
theorem stateAt_unchanged_of_no_write (prog : List MovInst) (lo hi r : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ prog.length)
    (hno : ∀ k (hk : k < prog.length), lo ≤ k → k < hi → prog[k].dst ≠ r) :
    stateAt prog hi r = stateAt prog lo r := by
  induction hi with
  | zero =>
    have : lo = 0 := by omega
    subst this; rfl
  | succ hi ih =>
    by_cases hEq : lo = hi + 1
    · subst hEq; rfl
    · have hle' : lo ≤ hi := by omega
      have hlt : hi < prog.length := Nat.lt_of_succ_le hhi
      rw [stateAt_succ prog hi hlt]
      unfold stepMov
      have hne : r ≠ prog[hi].dst := fun he => hno hi hlt hle' (Nat.lt_succ_self hi) he.symm
      simp only [hne, ↓reduceIte]
      exact ih hle' (Nat.le_of_lt hlt) (fun k hk h1 h2 => hno k hk h1 (Nat.lt_succ_of_lt h2))

/-- Maximum element satisfying a predicate on `[0, n)`. -/
theorem exists_max_below (P : Nat → Prop) (n : Nat)
    (hex : ∃ k, k < n ∧ P k) :
    ∃ m, m < n ∧ P m ∧ ∀ j, m < j → j < n → ¬ P j := by
  induction n with
  | zero =>
    obtain ⟨k, hk, _⟩ := hex
    omega
  | succ n ih =>
    by_cases htop : P n
    · exact ⟨n, Nat.lt_succ_self n, htop, fun j hj1 hj2 => by omega⟩
    · have hex' : ∃ k, k < n ∧ P k := by
        obtain ⟨k, hk, hpk⟩ := hex
        have hne : k ≠ n := fun he => htop (he ▸ hpk)
        exact ⟨k, by omega, hpk⟩
      obtain ⟨m, hm, hpm, hmax⟩ := ih hex'
      refine ⟨m, Nat.lt_succ_of_lt hm, hpm, ?_⟩
      intro j hj1 hj2
      by_cases hjn : j = n
      · subst hjn; exact htop
      · exact hmax j hj1 (by omega)

/-- Minimum element satisfying a predicate on `[0, n)`. -/
theorem exists_min_below (P : Nat → Prop) (n : Nat)
    (hex : ∃ k, k < n ∧ P k) :
    ∃ m, m < n ∧ P m ∧ ∀ j, j < m → ¬ P j := by
  induction n with
  | zero =>
    obtain ⟨k, hk, _⟩ := hex
    omega
  | succ n ih =>
    by_cases hex' : ∃ k, k < n ∧ P k
    · obtain ⟨m, hm, hpm, hmin⟩ := ih hex'
      exact ⟨m, Nat.lt_succ_of_lt hm, hpm, hmin⟩
    · obtain ⟨k, hk, hpk⟩ := hex
      have hkn : k = n := Classical.byContradiction fun hne => hex' ⟨k, by omega, hpk⟩
      subst hkn
      refine ⟨k, Nat.lt_succ_self k, hpk, ?_⟩
      intro j hj hjp
      exact hex' ⟨j, hj, hjp⟩

theorem nodup_map_of_inj_on {α β : Type} (f : α → β) (l : List α)
    (hnd : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨y, hy, hfy⟩ := hmem
      have hxy : y = x := hinj y (List.mem_cons_of_mem x hy) x (List.mem_cons_self ..) hfy
      exact hnd.1 (hxy ▸ hy)
    · exact ih hnd.2 (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))

/-- Pigeonhole lemma: any duplicate-free list of elements in `Fin N` has length `≤ N`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] (l1 l2 : List α)
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    have ha_in : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsub_tl : ∀ x ∈ tl, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun he => hnd.1 (he ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih (l2.erase a) hnd.2 hsub_tl
    have hlen : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha_in]
      have hpos : 0 < l2.length := List.length_pos_of_mem ha_in
      omega
    simp only [List.length_cons]
    omega

theorem nodup_fin_length_le (N : Nat) (l : List (Fin N)) (hnd : l.Nodup) : l.length ≤ N := by
  have h := nodup_length_le_of_subset l (List.finRange N) hnd (fun x _ => List.mem_finRange x)
  simpa using h

-- =========================================================================
-- 1. Theorem 1: Parallel-Move Lower Bound `m + c ≤ prog.length`
-- =========================================================================

theorem kova_par_move_lower_bound_m_plus_c
    (ntDests : List Nat) (pi : Nat → Nat) (pureCycles : List (List Nat))
    (prog : List MovInst)
    (h_nodup : ntDests.Nodup)
    (h_nt : ∀ d ∈ ntDests, pi d ≠ d)
    (h_real : ∀ d ∈ ntDests, execMovs id prog d = pi d)
    (h_cyc_sub : ∀ C ∈ pureCycles, ∀ u ∈ C, u ∈ ntDests)
    (h_cyc_nonempty : ∀ C ∈ pureCycles, C ≠ [])
    (h_cyc_closed : ∀ C ∈ pureCycles, ∀ u ∈ C, ∃ v ∈ C, pi v = u)
    (h_cyc_pure : ∀ C ∈ pureCycles, ∀ u ∈ C, ∀ w ∈ ntDests, pi w = u → w ∈ C)
    (h_cyc_disj : ∀ (i j : Fin pureCycles.length), i ≠ j → ∀ u, u ∈ pureCycles[i] → u ∉ pureCycles[j]) :
    ntDests.length + pureCycles.length ≤ prog.length := by
  -- Step 1: For every `d ∈ ntDests`, construct its last-write step `tLast d : Fin prog.length`
  have h_last : ∀ d ∈ ntDests, ∃ t : Fin prog.length,
      (instAt prog t).dst = d ∧
      stateAt prog t.val (instAt prog t).src = pi d ∧
      stateAt prog (t.val + 1) d ≠ d := by
    intro d hd
    have hne : stateAt prog 0 d ≠ pi d := by
      simpa [stateAt_zero] using (h_nt d hd).symm
    have hfin : stateAt prog prog.length d = pi d := by
      rw [stateAt_length]; exact h_real d hd
    obtain ⟨k0, hk0, hkd0, _⟩ := exists_write_of_val_change prog prog.length d (pi d) (Nat.le_refl _) hne hfin
    let P : Nat → Prop := fun k => ∃ hk : k < prog.length, prog[k].dst = d
    have hP_ex : ∃ k, k < prog.length ∧ P k := ⟨k0, hk0, ⟨hk0, hkd0⟩⟩
    obtain ⟨m, hm, hpm, hmax⟩ := exists_max_below P prog.length hP_ex
    obtain ⟨_, hmd⟩ := hpm
    have hno : ∀ k (hk : k < prog.length), m + 1 ≤ k → k < prog.length → prog[k].dst ≠ d := by
      intro k hk h1 h2 hkd
      exact hmax k (by omega) h2 ⟨hk, hkd⟩
    have h_eq_fin : stateAt prog prog.length d = stateAt prog (m + 1) d :=
      stateAt_unchanged_of_no_write prog (m + 1) prog.length d (by omega) (Nat.le_refl _) hno
    have h_m1 : stateAt prog (m + 1) d = pi d := by rw [← h_eq_fin]; exact hfin
    have h_src : stateAt prog m prog[m].src = pi d := by
      have hstep := stateAt_succ prog m hm
      rw [hstep] at h_m1
      unfold stepMov at h_m1
      have hdm : d = prog[m].dst := hmd.symm
      simpa [hdm] using h_m1
    exact ⟨⟨m, hm⟩, hmd, h_src, by rw [h_m1]; exact h_nt d hd⟩

  -- Step 2: For every pure cycle `i : Fin pureCycles.length`, construct its cycle-save step `tSave i`
  have h_save : ∀ i : Fin pureCycles.length, ∃ t : Fin prog.length, ∃ u0 ∈ pureCycles[i],
      stateAt prog t.val (instAt prog t).src = u0 ∧
      ∀ (k : Fin prog.length) (u : Nat), u ∈ pureCycles[i] → stateAt prog (k.val + 1) u ≠ u → t.val < k.val := by
    intro i
    let C := pureCycles[i]
    have hC_mem : C ∈ pureCycles := List.getElem_mem i.isLt
    have hC_ne : C ≠ [] := h_cyc_nonempty C hC_mem
    cases hC_cases : C with
    | nil => exact absurd hC_cases hC_ne
    | cons u_any _ =>
      have hu_any_in : u_any ∈ C := by rw [hC_cases]; exact List.mem_cons_self ..
      have hu_any_nt : u_any ∈ ntDests := h_cyc_sub C hC_mem u_any hu_any_in
      obtain ⟨tu, _, _, htu_chg⟩ := h_last u_any hu_any_nt
      let Q : Nat → Prop := fun k => ∃ u ∈ C, stateAt prog (k + 1) u ≠ u
      have hQ_ex : ∃ k, k < prog.length ∧ Q k := ⟨tu.val, tu.isLt, ⟨u_any, hu_any_in, htu_chg⟩⟩
      obtain ⟨t0, ht0, hQt0, hmin⟩ := exists_min_below Q prog.length hQ_ex
      have hall_intact : ∀ u ∈ C, stateAt prog t0 u = u := by
        intro u hu
        cases t0 with
        | zero => rfl
        | succ t0' =>
          exact Classical.byContradiction fun hne => hmin t0' (Nat.lt_succ_self t0') ⟨u, hu, hne⟩
      obtain ⟨u0, hu0_in, hu0_chg⟩ := hQt0
      have hu0_dst : prog[t0].dst = u0 := Classical.byContradiction fun hne => by
        rw [stateAt_succ prog t0 ht0] at hu0_chg
        unfold stepMov at hu0_chg
        have hne' : u0 ≠ prog[t0].dst := Ne.symm hne
        simp only [hne', ↓reduceIte] at hu0_chg
        exact hu0_chg (hall_intact u0 hu0_in)
      have hno_in_C : ∀ u ∈ C, stateAt prog (t0 + 1) u ≠ u0 := by
        intro u hu
        by_cases heq : u = u0
        · subst heq; exact hu0_chg
        · rw [stateAt_succ prog t0 ht0]
          unfold stepMov
          have hne' : u ≠ prog[t0].dst := by rw [hu0_dst]; exact heq
          simp only [hne', ↓reduceIte]
          rw [hall_intact u hu]
          exact heq
      obtain ⟨v0, hv0_in, hv0_pi⟩ := h_cyc_closed C hC_mem u0 hu0_in
      have hv0_fin : stateAt prog prog.length v0 = u0 := by
        rw [stateAt_length, h_real v0 (h_cyc_sub C hC_mem v0 hv0_in), hv0_pi]
      have hex_save_reg : ∃ r_save, stateAt prog (t0 + 1) r_save = u0 :=
        Classical.byContradiction fun hall_ne => by
          have h_abs : ∀ r, stateAt prog (t0 + 1) r ≠ u0 := fun r hr => hall_ne ⟨r, hr⟩
          exact stateAt_absent_forward prog (t0 + 1) prog.length u0 (by omega) h_abs v0 hv0_fin
      obtain ⟨r_save, hr_save⟩ := hex_save_reg
      have hr_not_in_C : r_save ∉ C := fun hmem => hno_in_C r_save hmem hr_save
      have hr_ne_u0 : r_save ≠ u0 := fun he => hr_not_in_C (he ▸ hu0_in)
      have hr_at_t0 : stateAt prog t0 r_save = u0 := by
        rw [stateAt_succ prog t0 ht0] at hr_save
        unfold stepMov at hr_save
        have hne' : r_save ≠ prog[t0].dst := by rw [hu0_dst]; exact hr_ne_u0
        simpa [hne'] using hr_save
      have hr_at_0 : stateAt prog 0 r_save ≠ u0 := by
        simpa [stateAt_zero] using hr_ne_u0
      obtain ⟨ts, hts_lt, _, hts_val⟩ :=
        exists_write_of_val_change prog t0 r_save u0 (Nat.le_of_lt ht0) hr_at_0 hr_at_t0
      have hts_prog : ts < prog.length := Nat.lt_trans hts_lt ht0
      refine ⟨⟨ts, hts_prog⟩, u0, hu0_in, hts_val, ?_⟩
      intro k u hu hk_chg
      have hk_ge_t0 : t0 ≤ k.val := Classical.byContradiction fun hlt =>
        hmin k.val (by omega) ⟨u, hu, hk_chg⟩
      dsimp only
      omega

  -- Step 3: Build injective disjoint lists into `Fin prog.length` and conclude by pigeonhole
  cases hnt_c : ntDests with
  | nil =>
    cases hcy_c : pureCycles with
    | nil => simp
    | cons C _ =>
      have hC_m : C ∈ pureCycles := by rw [hcy_c]; exact List.mem_cons_self ..
      cases hC_e : C with
      | nil => exact absurd hC_e (h_cyc_nonempty C hC_m)
      | cons u _ =>
        have hu_nt := h_cyc_sub C hC_m u (by rw [hC_e]; exact List.mem_cons_self ..)
        rw [hnt_c] at hu_nt
        cases hu_nt
  | cons d0 dRest =>
    have hd0 : d0 ∈ ntDests := by rw [hnt_c]; exact List.mem_cons_self ..
    have hprog_pos : 0 < prog.length := Nat.lt_of_le_of_lt (Nat.zero_le _) (Classical.choose (h_last d0 hd0)).isLt
    let fLast : Nat → Fin prog.length := fun d =>
      if hd : d ∈ ntDests then Classical.choose (h_last d hd) else ⟨0, hprog_pos⟩
    have hfLast_spec : ∀ d (hd : d ∈ ntDests),
        (instAt prog (fLast d)).dst = d ∧
        stateAt prog (fLast d).val (instAt prog (fLast d)).src = pi d ∧
        stateAt prog ((fLast d).val + 1) d ≠ d := by
      intro d hd
      have heq : fLast d = Classical.choose (h_last d hd) := by simp [fLast, hd]
      rw [heq]
      exact Classical.choose_spec (h_last d hd)
    let fSave : Fin pureCycles.length → Fin prog.length := fun i =>
      Classical.choose (h_save i)
    have hfSave_spec : ∀ i : Fin pureCycles.length, ∃ u0 ∈ pureCycles[i],
        stateAt prog (fSave i).val (instAt prog (fSave i)).src = u0 ∧
        ∀ (k : Fin prog.length) (u : Nat), u ∈ pureCycles[i] → stateAt prog (k.val + 1) u ≠ u → (fSave i).val < k.val :=
      fun i => Classical.choose_spec (h_save i)
    let L1 : List (Fin prog.length) := ntDests.map fLast
    let L2 : List (Fin prog.length) := (List.finRange pureCycles.length).map fSave
    have hnd1 : L1.Nodup := by
      apply nodup_map_of_inj_on fLast ntDests h_nodup
      intro d1 hd1 d2 hd2 heq
      have h1 := (hfLast_spec d1 hd1).1
      have h2 := (hfLast_spec d2 hd2).1
      rw [heq] at h1
      exact h1.symm.trans h2
    have hnd2 : L2.Nodup := by
      apply nodup_map_of_inj_on fSave (List.finRange pureCycles.length) (List.nodup_finRange _)
      intro i _ j _ heq
      exact Classical.byContradiction fun hne => by
        obtain ⟨u1, hu1, hval1, _⟩ := hfSave_spec i
        obtain ⟨u2, hu2, hval2, _⟩ := hfSave_spec j
        rw [heq] at hval1
        have hu_eq : u1 = u2 := hval1.symm.trans hval2
        exact h_cyc_disj i j hne u1 hu1 (hu_eq ▸ hu2)
    have hdisj : ∀ a ∈ L1, ∀ b ∈ L2, a ≠ b := by
      intro a ha b hb hab
      subst hab
      rw [List.mem_map] at ha hb
      obtain ⟨d, hd, hxd⟩ := ha
      obtain ⟨i, _, hxi⟩ := hb
      have heq : fLast d = fSave i := hxd.trans hxi.symm
      obtain ⟨_, hval_d, hchg_d⟩ := hfLast_spec d hd
      obtain ⟨u0, hu0, hval_s, hlt_s⟩ := hfSave_spec i
      have hpi_eq : pi d = u0 := by rw [← hval_d, heq, hval_s]
      have hd_in_C : d ∈ pureCycles[i] :=
        h_cyc_pure pureCycles[i] (List.getElem_mem i.isLt) u0 hu0 d hd hpi_eq
      have hlt := hlt_s (fLast d) d hd_in_C hchg_d
      rw [heq] at hlt
      exact Nat.lt_irrefl _ hlt
    have hnd_all : (L1 ++ L2).Nodup := List.nodup_append.mpr ⟨hnd1, hnd2, hdisj⟩
    have hle := nodup_fin_length_le prog.length (L1 ++ L2) hnd_all
    have hlen : (L1 ++ L2).length = (d0 :: dRest).length + pureCycles.length := by
      simp [L1, L2, hnt_c]; omega
    omega

-- =========================================================================
-- 2. Theorem 2: Two-Caller Swap Calling-Convention Lower Bound `3 * min(a, b)`
-- =========================================================================

/-- Exact `m + c` parallel-move cost for 2 distinct target registers `(d0, d1)` given caller regs `(s0, s1)`. -/
def parMoveCost2 (d0 d1 s0 s1 : Nat) : Nat :=
  let m := (if d0 == s0 then 0 else 1) + (if d1 == s1 then 0 else 1)
  let c := if d0 != s0 && d1 != s1 && d0 == s1 && d1 == s0 then 1 else 0
  m + c

theorem kova_cc_two_caller_swap_min_3ab (r0 r1 σ0 σ1 a b : Nat)
    (hr : r0 ≠ r1) (hσ : σ0 ≠ σ1) :
    3 * min a b ≤ a * parMoveCost2 σ0 σ1 r0 r1 + b * parMoveCost2 σ0 σ1 r1 r0 := by
  unfold parMoveCost2
  by_cases h00 : σ0 = r0 <;> by_cases h01 : σ0 = r1 <;>
    by_cases h10 : σ1 = r0 <;> by_cases h11 : σ1 = r1 <;>
    simp_all <;> omega

theorem kova_cc_two_caller_swap_attained (r0 r1 a b : Nat) (hr : r0 ≠ r1) :
    ∃ σ0 σ1, σ0 ≠ σ1 ∧
      a * parMoveCost2 σ0 σ1 r0 r1 + b * parMoveCost2 σ0 σ1 r1 r0 = 3 * min a b := by
  by_cases hle : a ≤ b
  · refine ⟨r1, r0, hr.symm, ?_⟩
    unfold parMoveCost2
    have hne' : r1 ≠ r0 := hr.symm
    simp_all
    omega
  · refine ⟨r0, r1, hr, ?_⟩
    unfold parMoveCost2
    have hne' : r1 ≠ r0 := hr.symm
    simp_all
    omega

/-- Any emitted sequence of plain register-to-register `MOV` instructions realizing
    `(d0, d1) ← (s0, s1)` for distinct targets `d0 ≠ d1` has length `≥ parMoveCost2 d0 d1 s0 s1`. -/
theorem parMoveCost2_le_prog_length (d0 d1 s0 s1 : Nat) (prog : List MovInst)
    (hd : d0 ≠ d1)
    (h0 : execMovs id prog d0 = s0)
    (h1 : execMovs id prog d1 = s1) :
    parMoveCost2 d0 d1 s0 s1 ≤ prog.length := by
  let pi : Nat → Nat := fun r => if r = d0 then s0 else if r = d1 then s1 else r
  have hpi0 : pi d0 = s0 := by simp [pi]
  have hpi1 : pi d1 = s1 := by simp [pi, Ne.symm hd]
  unfold parMoveCost2
  by_cases h00 : d0 = s0 <;> by_cases h11 : d1 = s1
  · simp [h00, h11]
  · simp only [h00, h11, beq_self_eq_true, bne_self_eq_false, Bool.false_and,
      ↓reduceIte, beq_iff_eq, Nat.zero_add]
    have hlb := kova_par_move_lower_bound_m_plus_c [d1] pi [] prog
      (by simp)
      (by intro d hm; simp at hm; subst hm; rw [hpi1]; exact Ne.symm h11)
      (by intro d hm; simp at hm; subst hm; rw [hpi1]; exact h1)
      (by simp) (by simp) (by simp) (by simp) (by intro i; exact Fin.elim0 i)
    simpa using hlb
  · simp only [h00, h11, beq_self_eq_true, bne_self_eq_false, Bool.and_false, Bool.false_and,
      ↓reduceIte, beq_iff_eq, Nat.add_zero]
    have hlb := kova_par_move_lower_bound_m_plus_c [d0] pi [] prog
      (by simp)
      (by intro d hm; simp at hm; subst hm; rw [hpi0]; exact Ne.symm h00)
      (by intro d hm; simp at hm; subst hm; rw [hpi0]; exact h0)
      (by simp) (by simp) (by simp) (by simp) (by intro i; exact Fin.elim0 i)
    simpa using hlb
  · by_cases hcyc : d0 = s1 ∧ d1 = s0
    · obtain ⟨h01, h10⟩ := hcyc
      have hlb := kova_par_move_lower_bound_m_plus_c [d0, d1] pi [[d0, d1]] prog
        (by simp [hd])
        (by
          intro d hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · rw [hpi0]; exact Ne.symm h00
          · rw [hpi1]; exact Ne.symm h11)
        (by
          intro d hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · rw [hpi0]; exact h0
          · rw [hpi1]; exact h1)
        (by intro C hC u hu; simp at hC; subst hC; exact hu)
        (by intro C hC; simp at hC; subst hC; simp)
        (by
          intro C hC u hu
          simp at hC; subst hC
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact ⟨d1, by simp, by rw [hpi1]; exact h01.symm⟩
          · exact ⟨d0, by simp, by rw [hpi0]; exact h10.symm⟩)
        (by intro C hC u _ w hw _; simp at hC; subst hC; exact hw)
        (by
          intro i j hij
          have hi : i.val < 1 := i.isLt
          have hj : j.val < 1 := j.isLt
          exact absurd (Fin.ext (by omega)) hij)
      simp only [List.length_cons, List.length_nil] at hlb
      simp_all
    · have hlb := kova_par_move_lower_bound_m_plus_c [d0, d1] pi [] prog
        (by simp [hd])
        (by
          intro d hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · rw [hpi0]; exact Ne.symm h00
          · rw [hpi1]; exact Ne.symm h11)
        (by
          intro d hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · rw [hpi0]; exact h0
          · rw [hpi1]; exact h1)
        (by simp) (by simp) (by simp) (by simp) (by intro i; exact Fin.elim0 i)
      simp only [List.length_cons, List.length_nil] at hlb
      have hcond : (d0 != s0 && d1 != s1 && d0 == s1 && d1 == s0) = false := by
        by_cases h01 : d0 = s1 <;> by_cases h10 : d1 = s0
        · exact absurd ⟨h01, h10⟩ hcyc
        · simp [h10]
        · simp [h01]
        · simp [h01]
      simp only [hcond, beq_iff_eq, h00, h11, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
      omega

/-- Phase 4.3 Emitted-Move Binding Theorem:
    For ANY calling-convention register assignment `(σ0, σ1)` (`σ0 ≠ σ1`) and ANY emitted plain-`MOV`
    programs `progA` (realizing `(σ0, σ1) ← (r0, r1)`) and `progB` (realizing `(σ0, σ1) ← (r1, r0)`),
    the weighted emitted `MOV` instruction count satisfies `3 * min(a, b) ≤ a * progA.length + b * progB.length`. -/
theorem kova_cc_two_caller_swap_emitted_moves_min_3ab
    (r0 r1 σ0 σ1 a b : Nat) (progA progB : List MovInst)
    (hr : r0 ≠ r1) (hσ : σ0 ≠ σ1)
    (hA0 : execMovs id progA σ0 = r0) (hA1 : execMovs id progA σ1 = r1)
    (hB0 : execMovs id progB σ0 = r1) (hB1 : execMovs id progB σ1 = r0) :
    3 * min a b ≤ a * progA.length + b * progB.length := by
  have hbase := kova_cc_two_caller_swap_min_3ab r0 r1 σ0 σ1 a b hr hσ
  have hA := parMoveCost2_le_prog_length σ0 σ1 r0 r1 progA hσ hA0 hA1
  have hB := parMoveCost2_le_prog_length σ0 σ1 r1 r0 progB hσ hB0 hB1
  have hmA : a * parMoveCost2 σ0 σ1 r0 r1 ≤ a * progA.length := Nat.mul_le_mul_left a hA
  have hmB : b * parMoveCost2 σ0 σ1 r1 r0 ≤ b * progB.length := Nat.mul_le_mul_left b hB
  omega

/-- Concrete 1-scratch emitted-move attainment: given any scratch register `tmp ∉ {r0, r1}`,
    there exist `σ0 ≠ σ1` and concrete `MOV` programs `progA, progB` attaining `3 * min(a, b)`. -/
theorem kova_cc_two_caller_swap_emitted_attained
    (r0 r1 tmp a b : Nat) (hr : r0 ≠ r1) (ht0 : tmp ≠ r0) (ht1 : tmp ≠ r1) :
    ∃ σ0 σ1 progA progB,
      σ0 ≠ σ1 ∧
      execMovs id progA σ0 = r0 ∧ execMovs id progA σ1 = r1 ∧
      execMovs id progB σ0 = r1 ∧ execMovs id progB σ1 = r0 ∧
      a * progA.length + b * progB.length = 3 * min a b := by
  let swap01 : List MovInst := [⟨tmp, r0⟩, ⟨r0, r1⟩, ⟨r1, tmp⟩]
  have hswap0 : execMovs id swap01 r0 = r1 := by
    simp [swap01, execMovs, stepMov, hr, Ne.symm ht1]
  have hswap1 : execMovs id swap01 r1 = r0 := by
    simp [swap01, execMovs, stepMov, ht0]
  by_cases hle : a ≤ b
  · refine ⟨r1, r0, swap01, [], hr.symm, hswap1, hswap0, rfl, rfl, ?_⟩
    simp [swap01]
    omega
  · refine ⟨r0, r1, [], swap01, hr, rfl, rfl, hswap0, hswap1, ?_⟩
    simp [swap01]
    omega

-- =========================================================================
-- 3. Theorem 3: General `k`-Arg Multi-Callsite Bipartite Assignment Lower Bound
-- =========================================================================

def totalWeight (k : Nat) (callsites : List (Nat × (Fin k → Nat))) : Nat :=
  (callsites.map Prod.fst).sum

def histWeight (k : Nat) (callsites : List (Nat × (Fin k → Nat))) (i : Fin k) (r : Nat) : Nat :=
  (callsites.map (fun cs => if cs.2 i == r then cs.1 else 0)).sum

def callsiteMismatchCount (k : Nat) (σ held : Fin k → Nat) : Nat :=
  ((List.finRange k).map (fun i => if σ i == held i then 0 else 1)).sum

def totalMismatchCost (k : Nat) (callsites : List (Nat × (Fin k → Nat))) (σ : Fin k → Nat) : Nat :=
  (callsites.map (fun cs => cs.1 * callsiteMismatchCount k σ cs.2)).sum

theorem histWeight_le_totalWeight (k : Nat) (callsites : List (Nat × (Fin k → Nat)))
    (i : Fin k) (r : Nat) :
    histWeight k callsites i r ≤ totalWeight k callsites := by
  induction callsites with
  | nil => simp [histWeight, totalWeight]
  | cons cs rest ih =>
    dsimp only [histWeight, totalWeight] at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    split <;> omega

theorem sum_map_zero {α : Type} (l : List α) : (l.map (fun _ => 0)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [ih]

theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem sum_map_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_map_le {α : Type} (l : List α) (f g : α → Nat) (hle : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hle x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => hle y (List.mem_cons_of_mem x hy))
    omega

/-- Exact histogram decomposition:
    `totalMismatchCost callsites σ = ∑_{i < k} (W - W_{i, σ(i)})`. -/
theorem totalMismatchCost_eq_hist_sum (k : Nat) (callsites : List (Nat × (Fin k → Nat)))
    (σ : Fin k → Nat) :
    totalMismatchCost k callsites σ =
      ((List.finRange k).map (fun i => totalWeight k callsites - histWeight k callsites i (σ i))).sum := by
  induction callsites with
  | nil =>
    simp only [totalMismatchCost, totalWeight, histWeight, List.map_nil, List.sum_nil, Nat.sub_self]
    exact (sum_map_zero (List.finRange k)).symm
  | cons cs rest ih =>
    have h_step : totalMismatchCost k (cs :: rest) σ =
        cs.1 * callsiteMismatchCount k σ cs.2 + totalMismatchCost k rest σ := by
      simp [totalMismatchCost]
    have h_cs : cs.1 * callsiteMismatchCount k σ cs.2 =
        ((List.finRange k).map (fun i => cs.1 - (if cs.2 i == σ i then cs.1 else 0))).sum := by
      unfold callsiteMismatchCount
      rw [← sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases heq : σ i = cs.2 i
      · simp [heq]
      · have hne : cs.2 i ≠ σ i := Ne.symm heq
        simp [heq, hne]
    rw [h_step, h_cs, ih, ← sum_map_add]
    congr 1
    apply List.map_congr_left
    intro i _
    have hle_rest : histWeight k rest i (σ i) ≤ totalWeight k rest :=
      histWeight_le_totalWeight k rest i (σ i)
    have htw : totalWeight k (cs :: rest) = cs.1 + totalWeight k rest := by simp [totalWeight]
    have hhw : histWeight k (cs :: rest) i (σ i) =
        (if cs.2 i == σ i then cs.1 else 0) + histWeight k rest i (σ i) := by simp [histWeight]
    rw [htw, hhw]
    by_cases hhit : cs.2 i = σ i
    · simp only [hhit, beq_self_eq_true, ↓reduceIte]
      omega
    · have hbeq : (cs.2 i == σ i) = false := beq_false_of_ne hhit
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      omega

/-- General `k`-arg multi-callsite calling-convention lower bound:
    For ANY per-parameter histogram upper bound `maxW` (`∀ i r, W_{i,r} ≤ maxW i`) and ANY
    injective register assignment `σ : Fin k → Nat`:
      1. `∑_{i < k} (W - maxW i) ≤ totalMismatchCost k callsites σ`, and
      2. For any valid weighted parallel-move realization costing `totalMismatchCost + extraCycleCost`,
         `∑_{i < k} (W - maxW i) ≤ totalMismatchCost k callsites σ ≤ totalMismatchCost + extraCycleCost`. -/
theorem kova_cc_bipartite_assign_lower_bound (k : Nat)
    (callsites : List (Nat × (Fin k → Nat)))
    (maxW : Fin k → Nat)
    (h_max : ∀ (i : Fin k) (r : Nat), histWeight k callsites i r ≤ maxW i)
    (σ : Fin k → Nat)
    (_h_inj : ∀ i j : Fin k, σ i = σ j → i = j)
    (extraCycleCost : List (Nat × (Fin k → Nat)) → (Fin k → Nat) → Nat) :
    ((List.finRange k).map (fun i => totalWeight k callsites - maxW i)).sum ≤
      totalMismatchCost k callsites σ ∧
    totalMismatchCost k callsites σ ≤
      totalMismatchCost k callsites σ + extraCycleCost callsites σ := by
  constructor
  · rw [totalMismatchCost_eq_hist_sum]
    apply sum_map_le
    intro i _
    have hle := h_max i (σ i)
    omega
  · exact Nat.le_add_right _ _

/-- Tight bipartite assignment optimality bracket:
    if `σStar` achieves minimum bipartite mismatch cost over all injective assignments into a
    register pool, then `colMaxLB ≤ cost(σStar) ≤ cost(σ)`. -/
theorem kova_cc_bipartite_opt_bracket (k : Nat)
    (callsites : List (Nat × (Fin k → Nat)))
    (maxW : Fin k → Nat)
    (h_max : ∀ (i : Fin k) (r : Nat), histWeight k callsites i r ≤ maxW i)
    (σStar σ : Fin k → Nat)
    (h_inj_star : ∀ i j : Fin k, σStar i = σStar j → i = j)
    (h_opt : totalMismatchCost k callsites σStar ≤ totalMismatchCost k callsites σ) :
    ((List.finRange k).map (fun i => totalWeight k callsites - maxW i)).sum ≤
      totalMismatchCost k callsites σStar ∧
    totalMismatchCost k callsites σStar ≤ totalMismatchCost k callsites σ :=
  ⟨(kova_cc_bipartite_assign_lower_bound k callsites maxW h_max σStar h_inj_star (fun _ _ => 0)).1, h_opt⟩

-- =========================================================================
-- 4. AArch64 `BIC` / `ORN` / `EON` Bitvector Equivalence (Pure Kernel, 0 `bv_decide`)
-- =========================================================================

theorem bv_xor_allOnes_eq_not (w : Nat) (y : BitVec w) :
    y ^^^ BitVec.allOnes w = ~~~y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

theorem a64_bic_orn_eon_bv64_equiv (x y : BitVec 64) :
    (x &&& (y ^^^ BitVec.allOnes 64) = x &&& ~~~y) ∧
    ((y ^^^ BitVec.allOnes 64) &&& x = x &&& ~~~y) ∧
    (x ||| (y ^^^ BitVec.allOnes 64) = x ||| ~~~y) ∧
    ((y ^^^ BitVec.allOnes 64) ||| x = x ||| ~~~y) ∧
    (x ^^^ (y ^^^ BitVec.allOnes 64) = x ^^^ ~~~y) ∧
    ((y ^^^ BitVec.allOnes 64) ^^^ x = x ^^^ ~~~y) := by
  rw [bv_xor_allOnes_eq_not]
  exact ⟨rfl, BitVec.and_comm .., rfl, BitVec.or_comm .., rfl, BitVec.xor_comm ..⟩

theorem a64_bic_orn_eon_bv32_equiv (x y : BitVec 32) :
    (x &&& (y ^^^ BitVec.allOnes 32) = x &&& ~~~y) ∧
    ((y ^^^ BitVec.allOnes 32) &&& x = x &&& ~~~y) ∧
    (x ||| (y ^^^ BitVec.allOnes 32) = x ||| ~~~y) ∧
    ((y ^^^ BitVec.allOnes 32) ||| x = x ||| ~~~y) ∧
    (x ^^^ (y ^^^ BitVec.allOnes 32) = x ^^^ ~~~y) ∧
    ((y ^^^ BitVec.allOnes 32) ^^^ x = x ^^^ ~~~y) := by
  rw [bv_xor_allOnes_eq_not]
  exact ⟨rfl, BitVec.and_comm .., rfl, BitVec.or_comm .., rfl, BitVec.xor_comm ..⟩

theorem a64_arena_align_up_bic_equiv (used mask : BitVec 64) :
    ((used + mask) &&& (mask ^^^ BitVec.allOnes 64)) = ((used + mask) &&& ~~~mask) := by
  rw [bv_xor_allOnes_eq_not]

-- =========================================================================
-- 5. AArch64 `cmp + dead cset + sub -> subs` Value & NZCV Equivalence (Pure Kernel)
-- =========================================================================

theorem a64_subs_cmp_sub_equiv_gen (w : Nat) (hw : 0 < w) (rn rm : BitVec w) :
    let diff := rn - rm
    let nFlag := diff.msb
    let zFlag := diff == BitVec.ofNat w 0
    let cFlag := BitVec.ule rm rn
    let vFlag := (rn.msb != rm.msb) && (diff.msb != rn.msb)
    (diff = rn - rm) ∧
    (zFlag = (rn == rm)) ∧
    ((!zFlag) = (rn != rm)) ∧
    ((nFlag != vFlag) = BitVec.slt rn rm) ∧
    ((zFlag || (nFlag != vFlag)) = BitVec.sle rn rm) ∧
    ((!zFlag && (nFlag == vFlag)) = BitVec.slt rm rn) ∧
    ((nFlag == vFlag) = BitVec.sle rm rn) ∧
    ((!cFlag) = BitVec.ult rn rm) ∧
    ((!cFlag || zFlag) = BitVec.ule rn rm) ∧
    ((cFlag && !zFlag) = BitVec.ult rm rn) ∧
    (cFlag = BitVec.ule rm rn) := by
  intro diff nFlag zFlag cFlag vFlag
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    conv => lhs; rw [show w = (w - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hpowI : (2 : Int) ^ w = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
    have h1 : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := by simp
    rw [h1, hpow]
    omega
  have hhalf_pos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos (w - 1)
  have hrn : rn.toNat < 2 ^ w := rn.isLt
  have hrm : rm.toNat < 2 ^ w := rm.isLt
  have hdiff_nat : diff.toNat = (rn.toNat + (2 ^ w - rm.toNat)) % 2 ^ w := by
    simp [diff, BitVec.toNat_sub, Nat.add_comm]
  have hmsb_eq : ∀ x : BitVec w, x.msb = decide (2 ^ (w - 1) ≤ x.toNat) := fun x =>
    BitVec.msb_eq_decide x
  have hslt_nat : ∀ a b : BitVec w,
      BitVec.slt a b = decide (
        (if 2 ^ (w - 1) ≤ a.toNat then (a.toNat : Int) - ((2 ^ w : Nat) : Int) else (a.toNat : Int)) <
        (if 2 ^ (w - 1) ≤ b.toNat then (b.toNat : Int) - ((2 ^ w : Nat) : Int) else (b.toNat : Int))) := by
    intro a b
    simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond]
    by_cases ha : 2 ^ (w - 1) ≤ a.toNat <;> by_cases hb : 2 ^ (w - 1) ≤ b.toNat
    · have ha2 : ¬ (2 * a.toNat < 2 ^ w) := by omega
      have hb2 : ¬ (2 * b.toNat < 2 ^ w) := by omega
      simp [ha, hb, ha2, hb2]
    · have ha2 : ¬ (2 * a.toNat < 2 ^ w) := by omega
      have hb2 : 2 * b.toNat < 2 ^ w := by omega
      simp [ha, hb, ha2, hb2]
    · have ha2 : 2 * a.toNat < 2 ^ w := by omega
      have hb2 : ¬ (2 * b.toNat < 2 ^ w) := by omega
      simp [ha, hb, ha2, hb2]
    · have ha2 : 2 * a.toNat < 2 ^ w := by omega
      have hb2 : 2 * b.toNat < 2 ^ w := by omega
      simp [ha, hb, ha2, hb2]
  have hsle_nat : ∀ a b : BitVec w,
      BitVec.sle a b = decide (
        (if 2 ^ (w - 1) ≤ a.toNat then (a.toNat : Int) - ((2 ^ w : Nat) : Int) else (a.toNat : Int)) ≤
        (if 2 ^ (w - 1) ≤ b.toNat then (b.toNat : Int) - ((2 ^ w : Nat) : Int) else (b.toNat : Int))) := by
    intro a b
    simp only [BitVec.sle, BitVec.toInt_eq_toNat_cond]
    by_cases ha : 2 ^ (w - 1) ≤ a.toNat <;> by_cases hb : 2 ^ (w - 1) ≤ b.toNat
    · have ha2 : ¬ (2 * a.toNat < 2 ^ w) := by omega
      have hb2 : ¬ (2 * b.toNat < 2 ^ w) := by omega
      simp [ha, hb, ha2, hb2]
    · have ha2 : ¬ (2 * a.toNat < 2 ^ w) := by omega
      have hb2 : 2 * b.toNat < 2 ^ w := by omega
      simp [ha, hb, ha2, hb2]
    · have ha2 : 2 * a.toNat < 2 ^ w := by omega
      have hb2 : ¬ (2 * b.toNat < 2 ^ w) := by omega
      simp [ha, hb, ha2, hb2]
    · have ha2 : 2 * a.toNat < 2 ^ w := by omega
      have hb2 : 2 * b.toNat < 2 ^ w := by omega
      simp [ha, hb, ha2, hb2]
  have hz_eq : zFlag = (rn == rm) := by
    have h0 : (BitVec.ofNat w 0).toNat = 0 := by simp
    cases h : (rn == rm)
    · have hne : rn.toNat ≠ rm.toNat := by
        intro heq
        have : rn = rm := BitVec.eq_of_toNat_eq heq
        simp [this] at h
      have hdnz : diff.toNat ≠ 0 := by
        rw [hdiff_nat]
        by_cases hle : rm.toNat ≤ rn.toNat
        · have : (rn.toNat + (2 ^ w - rm.toNat)) % 2 ^ w = rn.toNat - rm.toNat := by
            rw [show rn.toNat + (2 ^ w - rm.toNat) = 2 ^ w + (rn.toNat - rm.toNat) by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [Nat.mod_eq_of_lt (by omega)]
          omega
      have hdz : diff ≠ BitVec.ofNat w 0 := fun he => hdnz (by rw [he, h0])
      simp [zFlag, beq_false_of_ne hdz]
    · have heq : rn = rm := beq_iff_eq.mp h
      subst heq
      have hdz : diff = BitVec.ofNat w 0 := by
        apply BitVec.eq_of_toNat_eq
        rw [hdiff_nat, h0, show rn.toNat + (2 ^ w - rn.toNat) = 2 ^ w by omega, Nat.mod_self]
      simp [zFlag, hdz]
  have hnv_eq : (nFlag != vFlag) = BitVec.slt rn rm := by
    have hdiff_msb : diff.msb = decide (2 ^ (w - 1) ≤ diff.toNat) := hmsb_eq diff
    have hrn_msb : rn.msb = decide (2 ^ (w - 1) ≤ rn.toNat) := hmsb_eq rn
    have hrm_msb : rm.msb = decide (2 ^ (w - 1) ≤ rm.toNat) := hmsb_eq rm
    rw [hslt_nat]
    dsimp only [nFlag, vFlag]
    rw [hdiff_msb, hrn_msb, hrm_msb]
    by_cases hle : rm.toNat ≤ rn.toNat
    · have hd_exact : diff.toNat = rn.toNat - rm.toNat := by
        rw [hdiff_nat, show rn.toNat + (2 ^ w - rm.toNat) = 2 ^ w + (rn.toNat - rm.toNat) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hd_exact]
      by_cases ha : 2 ^ (w - 1) ≤ rn.toNat <;> by_cases hb : 2 ^ (w - 1) ≤ rm.toNat <;>
        by_cases hd : 2 ^ (w - 1) ≤ rn.toNat - rm.toNat <;>
        simp [ha, hb, hd]
      all_goals first
        | rfl
        | (symm; exact decide_eq_true (by omega))
        | (symm; exact decide_eq_false (by omega))
        | omega
    · have hd_exact : diff.toNat = rn.toNat + (2 ^ w - rm.toNat) := by
        rw [hdiff_nat, Nat.mod_eq_of_lt (by omega)]
      rw [hd_exact]
      by_cases ha : 2 ^ (w - 1) ≤ rn.toNat <;> by_cases hb : 2 ^ (w - 1) ≤ rm.toNat <;>
        by_cases hd : 2 ^ (w - 1) ≤ rn.toNat + (2 ^ w - rm.toNat) <;>
        simp [ha, hb, hd]
      all_goals first
        | rfl
        | (symm; exact decide_eq_true (by omega))
        | (symm; exact decide_eq_false (by omega))
        | omega
  have hbeq_nat : (rn == rm) = decide (rn.toNat = rm.toNat) := by
    by_cases he : rn.toNat = rm.toNat
    · have : rn = rm := BitVec.eq_of_toNat_eq he
      simp [this]
    · have : rn ≠ rm := fun h => he (congrArg BitVec.toNat h)
      simp [beq_false_of_ne this, he]
  refine ⟨rfl, hz_eq, ?_, hnv_eq, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp [hz_eq, bne]
  · rw [hz_eq, hnv_eq, hslt_nat, hsle_nat, hbeq_nat]
    by_cases ha : 2 ^ (w - 1) ≤ rn.toNat <;> by_cases hb : 2 ^ (w - 1) ≤ rm.toNat <;>
      by_cases hlt : rn.toNat < rm.toNat <;> by_cases heq : rn.toNat = rm.toNat
    all_goals simp only [ha, hb, heq, ↓reduceIte, decide_true, decide_false, Bool.true_or, Bool.false_or]
    all_goals first
      | rfl
      | (exact decide_eq_true (by omega))
      | (exact decide_eq_false (by omega))
      | (symm; exact decide_eq_true (by omega))
      | (symm; exact decide_eq_false (by omega))
      | (congr 1; apply propext; omega)
  · rw [hz_eq, hbeq_nat]
    have hnb : (nFlag == vFlag) = !(nFlag != vFlag) := by cases nFlag <;> cases vFlag <;> rfl
    rw [hnb, hnv_eq, hslt_nat, hslt_nat]
    by_cases ha : 2 ^ (w - 1) ≤ rn.toNat <;> by_cases hb : 2 ^ (w - 1) ≤ rm.toNat <;>
      by_cases hlt : rn.toNat < rm.toNat <;> by_cases heq : rn.toNat = rm.toNat
    all_goals simp only [ha, hb, heq, ↓reduceIte, decide_true, decide_false, Bool.not_true,
      Bool.not_false, Bool.true_and, Bool.false_and]
    all_goals first
      | rfl
      | (symm; exact decide_eq_true (by omega))
      | (symm; exact decide_eq_false (by omega))
      | (rw [show decide _ = true from decide_eq_true (by omega)]; symm; exact decide_eq_false (by omega))
      | (rw [show decide _ = false from decide_eq_false (by omega)]; symm; exact decide_eq_true (by omega))
  · have hnb : (nFlag == vFlag) = !(nFlag != vFlag) := by cases nFlag <;> cases vFlag <;> rfl
    rw [hnb, hnv_eq, hslt_nat, hsle_nat]
    by_cases ha : 2 ^ (w - 1) ≤ rn.toNat <;> by_cases hb : 2 ^ (w - 1) ≤ rm.toNat <;>
      by_cases hlt : rn.toNat < rm.toNat <;> by_cases heq : rn.toNat = rm.toNat
    all_goals simp only [ha, hb, ↓reduceIte]
    all_goals first
      | (rw [show decide _ = true from decide_eq_true (by omega)]; symm; exact decide_eq_false (by omega))
      | (rw [show decide _ = false from decide_eq_false (by omega)]; symm; exact decide_eq_true (by omega))
  · simp only [cFlag, BitVec.ule, BitVec.ult]
    by_cases hle : rm.toNat ≤ rn.toNat
    · rw [decide_eq_true hle]; symm; exact decide_eq_false (by omega)
    · rw [decide_eq_false hle]; symm; exact decide_eq_true (by omega)
  · rw [hz_eq, hbeq_nat]
    simp only [cFlag, BitVec.ule]
    by_cases hle : rm.toNat ≤ rn.toNat <;> by_cases heq : rn.toNat = rm.toNat
    all_goals simp only [hle, heq, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.or_true, Bool.or_false]
    all_goals first | rfl | (symm; exact decide_eq_true (by omega)) | (symm; exact decide_eq_false (by omega))
  · rw [hz_eq, hbeq_nat]
    simp only [cFlag, BitVec.ule, BitVec.ult]
    by_cases hle : rm.toNat ≤ rn.toNat <;> by_cases heq : rn.toNat = rm.toNat
    all_goals simp only [hle, heq, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.and_false]
    all_goals first | rfl | (symm; exact decide_eq_true (by omega)) | (symm; exact decide_eq_false (by omega))

theorem a64_subs_cmp_sub_bv64_equiv (rn rm : BitVec 64) :
    let diff := rn - rm
    let nFlag := diff.msb
    let zFlag := diff == BitVec.ofNat 64 0
    let cFlag := BitVec.ule rm rn
    let vFlag := (rn.msb != rm.msb) && (diff.msb != rn.msb)
    (diff = rn - rm) ∧
    (zFlag = (rn == rm)) ∧
    ((!zFlag) = (rn != rm)) ∧
    ((nFlag != vFlag) = BitVec.slt rn rm) ∧
    ((zFlag || (nFlag != vFlag)) = BitVec.sle rn rm) ∧
    ((!zFlag && (nFlag == vFlag)) = BitVec.slt rm rn) ∧
    ((nFlag == vFlag) = BitVec.sle rm rn) ∧
    ((!cFlag) = BitVec.ult rn rm) ∧
    ((!cFlag || zFlag) = BitVec.ule rn rm) ∧
    ((cFlag && !zFlag) = BitVec.ult rm rn) ∧
    (cFlag = BitVec.ule rm rn) :=
  a64_subs_cmp_sub_equiv_gen 64 (by omega) rn rm

theorem a64_subs_cmp_sub_bv32_equiv (rn rm : BitVec 32) :
    let diff := rn - rm
    let nFlag := diff.msb
    let zFlag := diff == BitVec.ofNat 32 0
    let cFlag := BitVec.ule rm rn
    let vFlag := (rn.msb != rm.msb) && (diff.msb != rn.msb)
    (diff = rn - rm) ∧
    (zFlag = (rn == rm)) ∧
    ((!zFlag) = (rn != rm)) ∧
    ((nFlag != vFlag) = BitVec.slt rn rm) ∧
    ((zFlag || (nFlag != vFlag)) = BitVec.sle rn rm) ∧
    ((!zFlag && (nFlag == vFlag)) = BitVec.slt rm rn) ∧
    ((nFlag == vFlag) = BitVec.sle rm rn) ∧
    ((!cFlag) = BitVec.ult rn rm) ∧
    ((!cFlag || zFlag) = BitVec.ule rn rm) ∧
    ((cFlag && !zFlag) = BitVec.ult rm rn) ∧
    (cFlag = BitVec.ule rm rn) :=
  a64_subs_cmp_sub_equiv_gen 32 (by omega) rn rm

-- =========================================================================
-- 6. Post-RA Local Copy Reorder Soundness (`M_COPY tmp, src; mid; M_COPY dst, tmp`)
-- =========================================================================

theorem execMovs_indep_step (st1 st2 : RegState) (mid : List MovInst) (tmp dst : Nat)
    (h_mid : ∀ m ∈ mid, m.dst ≠ tmp ∧ m.dst ≠ dst ∧ m.src ≠ tmp ∧ m.src ≠ dst)
    (h_agree : ∀ r, r ≠ tmp → r ≠ dst → st1 r = st2 r) :
    (∀ r, r ≠ tmp → r ≠ dst → execMovs st1 mid r = execMovs st2 mid r) ∧
    execMovs st1 mid tmp = st1 tmp ∧
    execMovs st2 mid dst = st2 dst := by
  induction mid generalizing st1 st2 with
  | nil =>
    exact ⟨h_agree, rfl, rfl⟩
  | cons m rest ih =>
    have hm := h_mid m (List.mem_cons_self ..)
    have hrest : ∀ m' ∈ rest, m'.dst ≠ tmp ∧ m'.dst ≠ dst ∧ m'.src ≠ tmp ∧ m'.src ≠ dst :=
      fun m' hm' => h_mid m' (List.mem_cons_of_mem m hm')
    have h_agree' : ∀ r, r ≠ tmp → r ≠ dst → stepMov st1 m r = stepMov st2 m r := by
      intro r hrt hrd
      unfold stepMov
      split
      · exact h_agree m.src hm.2.2.1 hm.2.2.2
      · exact h_agree r hrt hrd
    obtain ⟨h1, h2, h3⟩ := ih (stepMov st1 m) (stepMov st2 m) hrest h_agree'
    refine ⟨h1, ?_, ?_⟩
    · rw [execMovs_cons, h2]
      unfold stepMov
      have hne : tmp ≠ m.dst := Ne.symm hm.1
      simp only [hne, ↓reduceIte]
    · rw [execMovs_cons, h3]
      unfold stepMov
      have hne : dst ≠ m.dst := Ne.symm hm.2.1
      simp only [hne, ↓reduceIte]

/-- Post-RA local copy-reorder equivalence:
    Replacing `M_COPY tmp, src; mid; M_COPY dst, tmp` (with `tmp` dead after the sequence
    and `mid` disjoint from `{tmp, dst}`) by `M_COPY dst, src; mid` preserves every live
    register `q ≠ tmp` bit-for-bit. -/
theorem post_ra_copy_reorder_equiv (st : RegState) (tmp src dst : Nat) (mid : List MovInst)
    (_h_dt : dst ≠ tmp) (_h_st : src ≠ tmp)
    (h_mid : ∀ m ∈ mid, m.dst ≠ tmp ∧ m.dst ≠ dst ∧ m.src ≠ tmp ∧ m.src ≠ dst)
    (q : Nat) (hq : q ≠ tmp) :
    execMovs st (⟨tmp, src⟩ :: mid ++ [⟨dst, tmp⟩]) q =
      execMovs st (⟨dst, src⟩ :: mid) q := by
  rw [execMovs_cons, execMovs_append, execMovs_cons]
  have h_agree : ∀ r, r ≠ tmp → r ≠ dst → stepMov st ⟨tmp, src⟩ r = stepMov st ⟨dst, src⟩ r := by
    intro r hrt hrd
    unfold stepMov
    simp only [hrt, hrd, ↓reduceIte]
  obtain ⟨h_other, h_tmp, h_dst⟩ :=
    execMovs_indep_step (stepMov st ⟨tmp, src⟩) (stepMov st ⟨dst, src⟩) mid tmp dst h_mid h_agree
  change (if q = dst then execMovs (stepMov st ⟨tmp, src⟩) mid tmp
          else execMovs (stepMov st ⟨tmp, src⟩) mid q) = _
  by_cases hqd : q = dst
  · simp only [hqd, ↓reduceIte]
    rw [h_tmp, h_dst]
    simp [stepMov]
  · simp only [hqd, ↓reduceIte]
    exact h_other q hq hqd

-- =========================================================================
-- 7. Win64 Frameless Leaf `affine(x, y) = k*x + y` (k ∈ {3, 5, 9})
--    Exact Emitted Machine-Code Verification & Strict 7-Insn / 19-Byte Savings
-- =========================================================================

abbrev Word64 := BitVec 64

structure Win64Cpu where
  rcx : Word64
  rdx : Word64
  rax : Word64
  r8  : Word64
  rbx : Word64
  rbp : Word64
  rsi : Word64
  rdi : Word64
  r12 : Word64
  r13 : Word64
  r14 : Word64
  r15 : Word64
  rsp : Int
  pc  : Word64
  mem : Int → Word64

inductive Win64Op where
  | pushBP
  | setBP
  | alloc16
  | lea3     -- `lea rax, [rcx + rcx*2]`
  | lea5     -- `lea rax, [rcx + rcx*4]`
  | lea9     -- `lea rax, [rcx + rcx*8]`
  | moveY    -- `mov r8, rdx`
  | addTemp  -- `add r8, rax`
  | fromTemp -- `mov rax, r8`
  | free16   -- `add rsp, 16`
  | popBP    -- `pop rbp`
  | addY     -- `add rax, rdx`
  | ret      -- `ret`
  deriving DecidableEq

def win64OpBytes : Win64Op → List Nat
  | .pushBP   => [0x55]
  | .setBP    => [0x48, 0x89, 0xe5]
  | .alloc16  => [0x48, 0x83, 0xec, 0x10]
  | .lea3     => [0x48, 0x8d, 0x04, 0x49]
  | .lea5     => [0x48, 0x8d, 0x04, 0x89]
  | .lea9     => [0x48, 0x8d, 0x04, 0xc9]
  | .moveY    => [0x49, 0x89, 0xd0]
  | .addTemp  => [0x49, 0x01, 0xc0]
  | .fromTemp => [0x4c, 0x89, 0xc0]
  | .free16   => [0x48, 0x83, 0xc4, 0x10]
  | .popBP    => [0x5d]
  | .addY     => [0x48, 0x01, 0xd0]
  | .ret      => [0xc3]

def win64Step (s : Win64Cpu) : Win64Op → Win64Cpu
  | .pushBP   => { s with rsp := s.rsp - 8, mem := fun p => if p = s.rsp - 8 then s.rbp else s.mem p }
  | .setBP    => { s with rbp := BitVec.ofInt 64 s.rsp }
  | .alloc16  => { s with rsp := s.rsp - 16 }
  | .lea3     => { s with rax := s.rcx + 2#64 * s.rcx }
  | .lea5     => { s with rax := s.rcx + 4#64 * s.rcx }
  | .lea9     => { s with rax := s.rcx + 8#64 * s.rcx }
  | .moveY    => { s with r8 := s.rdx }
  | .addTemp  => { s with r8 := s.r8 + s.rax }
  | .fromTemp => { s with rax := s.r8 }
  | .free16   => { s with rsp := s.rsp + 16 }
  | .popBP    => { s with rbp := s.mem s.rsp, rsp := s.rsp + 8 }
  | .addY     => { s with rax := s.rax + s.rdx }
  | .ret      => { s with pc := s.mem s.rsp, rsp := s.rsp + 8 }

def win64Affine5Baseline : List Win64Op :=
  [.pushBP, .setBP, .alloc16, .lea5, .moveY, .addTemp, .fromTemp, .free16, .popBP, .ret]

def win64Affine5Leaf : List Win64Op := [.lea5, .addY, .ret]
def win64Affine3Leaf : List Win64Op := [.lea3, .addY, .ret]
def win64Affine9Leaf : List Win64Op := [.lea9, .addY, .ret]

def win64NonvolPreserved (entry final : Win64Cpu) : Prop :=
  final.rbx = entry.rbx ∧
  final.rbp = entry.rbp ∧
  final.rsi = entry.rsi ∧
  final.rdi = entry.rdi ∧
  final.r12 = entry.r12 ∧
  final.r13 = entry.r13 ∧
  final.r14 = entry.r14 ∧
  final.r15 = entry.r15

def win64LeafSpec (k : Word64) (entry final : Win64Cpu) : Prop :=
  final.rax = k * entry.rcx + entry.rdx ∧
  win64NonvolPreserved entry final ∧
  final.rsp = entry.rsp + 8 ∧
  final.pc = entry.mem entry.rsp ∧
  ∀ addr, final.mem addr = entry.mem addr

private theorem bv64_scale_add (x : Word64) (a : Word64) : x + a * x = (1#64 + a) * x := by
  rw [BitVec.add_mul, BitVec.one_mul]

/-- Kova W2-1 3-instruction / 8-byte Win64 leaf `affine(x, y) = 5*x + y` satisfies full Win64 ABI
    (`rax' = 5*rcx + rdx mod 2^64`, all nonvolatile GPRs & every memory address untouched, `rsp' = rsp + 8`). -/
theorem win64_affine5_leaf_correct (s : Win64Cpu) :
    win64LeafSpec 5#64 s (win64Affine5Leaf.foldl win64Step s) := by
  simp [win64LeafSpec, win64NonvolPreserved, win64Affine5Leaf, win64Step]
  rw [bv64_scale_add s.rcx 4#64]
  rfl

/-- Exact semantic refinement: the 3-insn leaf matches the 10-insn baseline on `rax`, `pc`, `rsp`,
    every Win64 nonvolatile register, and every memory location outside the baseline's spill word `[rsp-8]`. -/
theorem win64_affine5_leaf_refines_baseline (s : Win64Cpu) :
    let opt := win64Affine5Leaf.foldl win64Step s
    let base := win64Affine5Baseline.foldl win64Step s
    opt.rax = base.rax ∧
    opt.pc = base.pc ∧
    opt.rsp = base.rsp ∧
    win64NonvolPreserved s opt ∧
    win64NonvolPreserved s base ∧
    (∀ addr, addr ≠ s.rsp - 8 → opt.mem addr = base.mem addr) := by
  have hne : s.rsp ≠ s.rsp - 8 := by omega
  have hrsp : s.rsp - 8 - 16 + 16 = s.rsp - 8 := by omega
  have hrsp2 : s.rsp - 8 + 8 = s.rsp := by omega
  simp [win64Affine5Leaf, win64Affine5Baseline, win64Step, win64NonvolPreserved, hrsp, hrsp2, hne]
  refine ⟨BitVec.add_comm (s.rcx + 4#64 * s.rcx) s.rdx, ?_⟩
  intro addr haddr
  simp [haddr]

theorem win64_affine3_leaf_correct (s : Win64Cpu) :
    win64LeafSpec 3#64 s (win64Affine3Leaf.foldl win64Step s) := by
  simp [win64LeafSpec, win64NonvolPreserved, win64Affine3Leaf, win64Step]
  rw [bv64_scale_add s.rcx 2#64]
  rfl

theorem win64_affine9_leaf_correct (s : Win64Cpu) :
    win64LeafSpec 9#64 s (win64Affine9Leaf.foldl win64Step s) := by
  simp [win64LeafSpec, win64NonvolPreserved, win64Affine9Leaf, win64Step]
  rw [bv64_scale_add s.rcx 8#64]
  rfl

/-- Exact emitted Win64 COFF byte witnesses and strict instruction/byte reduction (`10 -> 3`, `27B -> 8B`). -/
theorem win64_affine5_leaf_exact_bytes_and_savings :
    win64Affine5Leaf.flatMap win64OpBytes = [0x48, 0x8d, 0x04, 0x89, 0x48, 0x01, 0xd0, 0xc3] ∧
    win64Affine3Leaf.flatMap win64OpBytes = [0x48, 0x8d, 0x04, 0x49, 0x48, 0x01, 0xd0, 0xc3] ∧
    win64Affine9Leaf.flatMap win64OpBytes = [0x48, 0x8d, 0x04, 0xc9, 0x48, 0x01, 0xd0, 0xc3] ∧
    win64Affine5Baseline.length = 10 ∧
    win64Affine5Leaf.length = 3 ∧
    win64Affine5Baseline.length - win64Affine5Leaf.length = 7 ∧
    (win64Affine5Baseline.flatMap win64OpBytes).length = 27 ∧
    (win64Affine5Leaf.flatMap win64OpBytes).length = 8 ∧
    (win64Affine5Baseline.flatMap win64OpBytes).length - (win64Affine5Leaf.flatMap win64OpBytes).length = 19 := by
  decide

/-- Track K6 `D-81` Move-Count Optimality Status (mirrors `backend/verify/loop_witness.taut::MoveOptStatus`). -/
inductive K6MoveOptStatus where
  | optimalWithin
  | boundedGap
  | contradiction
  deriving DecidableEq

/-- Pure model of `backend/verify/loop_witness.taut::certify_loop_mov_bracket`.
    Fails closed with `.contradiction` whenever `lRaw > uEmitted` OR `lRaw > c0`! -/
def k6ClassifyMoveBracket (c0 lRaw uEmitted : Nat) : K6MoveOptStatus :=
  if lRaw > uEmitted || lRaw > c0 then .contradiction
  else if lRaw = uEmitted then .optimalWithin
  else .boundedGap

/-- Track K6 `D-81` Optimality Bracket Theorem (`backend/verify/loop_witness.taut::certify_loop_mov_bracket`):
    Whenever `lRaw ≤ opt ≤ uEmitted ≤ c0`, the move-count receipt is NEVER `contradiction`,
    certifies `optimalWithin` iff `uEmitted = lRaw` (forcing `opt = lRaw` and `gap = 0`),
    bounds `opt - lRaw ≤ uEmitted - lRaw`, and guarantees non-negative savings `uEmitted ≤ c0`.
    Conversely, ANY `lRaw > uEmitted` OR `lRaw > c0` fails closed with `contradiction`. -/
theorem k6_loop_mov_optimality_bracket
    (c0 lRaw opt uEmitted : Nat)
    (hLower : lRaw ≤ opt) (hUpper : opt ≤ uEmitted) (hBase : uEmitted ≤ c0) :
    k6ClassifyMoveBracket c0 lRaw uEmitted ≠ .contradiction ∧
    (k6ClassifyMoveBracket c0 lRaw uEmitted = .optimalWithin ↔ uEmitted = lRaw) ∧
    (uEmitted = lRaw → opt = lRaw ∧ uEmitted - lRaw = 0) ∧
    opt - lRaw ≤ uEmitted - lRaw ∧
    uEmitted ≤ c0 ∧
    (∀ cBad lBad uBad : Nat, lBad > uBad ∨ lBad > cBad → k6ClassifyMoveBracket cBad lBad uBad = .contradiction) := by
  have hLU : lRaw ≤ uEmitted := Nat.le_trans hLower hUpper
  have hLC : lRaw ≤ c0 := Nat.le_trans hLU hBase
  have hNotGtU : ¬ lRaw > uEmitted := Nat.not_lt.mpr hLU
  have hNotGtC : ¬ lRaw > c0 := Nat.not_lt.mpr hLC
  refine ⟨?_, ?_, ?_, ?_, hBase, ?_⟩
  · simp [k6ClassifyMoveBracket, hNotGtU, hNotGtC]
    split <;> decide
  · simp [k6ClassifyMoveBracket, hNotGtU, hNotGtC]
    constructor
    · intro h
      by_cases heq : lRaw = uEmitted
      · exact heq.symm
      · simp [heq] at h
    · intro h
      simp [h]
  · intro heq
    omega
  · omega
  · intro cBad lBad uBad hBad
    rcases hBad with hGtU | hGtC
    · simp [k6ClassifyMoveBracket, hGtU]
    · simp [k6ClassifyMoveBracket, hGtC]

end KovaOptimality
