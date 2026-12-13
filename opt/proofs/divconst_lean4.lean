/-
  opt/proofs/divconst_lean4.lean — Machine-Checked Universal 64-Bit `DivConst` Proofs (Lean 4 Kernel)
  Zero external dependencies (pure Lean 4 `Init`, zero Mathlib, zero `sorry`, standard axioms only).

  Proves the exact universal soundness theorems whose hypotheses are independently checked at
  compile time by `opt/divconst.taut` (`divconst_verify_u64_cert` & `divconst_verify_s64_cert`):
    1. `udiv_pow2_sound`, `urem_pow2_sound`
    2. `udiv_big_sound`, `urem_big_sound`
    3. `udiv_magic_sound` (universal `∀ d M P n : Nat`)
    4. `udiv_magic_add_mid` & `udiv_magic_add_sound` (overflow-free `t + (n - t) / 2` identity)
    5. `urem_from_udiv_sound`
    6. `sdiv_int_min_sound`, `sdiv_neg_divisor_sound`, `sdiv_pow2_sound`
    7. `sdiv_magic_pos_sound` (universal `∀ n ∈ [-2^63, 2^63-1]`, `d ≥ 3`)
    8. `sdiv_magic_neg_sound` (universal `∀ n ∈ [-2^63, 2^63-1]`, `d ≤ -3`, strict `r * 2^63 < P`)
    9. `srem_from_sdiv_sound`
-/

namespace KovaDivConst

/-- Helper: `x * P ≤ y < (x + 1) * P` determines exact `Nat` quotient `y / P = x`. -/
private theorem nat_div_eq_of_bounds {y P x : Nat} (hP : 0 < P)
    (hlo : x * P ≤ y) (hhi : y < (x + 1) * P) : y / P = x := by
  have h1 : x ≤ y / P := by
    have := Nat.div_le_div_right (c := P) hlo
    rw [Nat.mul_div_cancel _ hP] at this
    exact this
  have h2 : y / P < x + 1 := by
    have : y < P * (x + 1) := by rw [Nat.mul_comm]; exact hhi
    exact Nat.div_lt_of_lt_mul this
  omega

/-- Helper: `Int.fdiv` on nonnegative casts equals `Nat` division. -/
private theorem natCast_fdiv (a b : Nat) :
    Int.fdiv (a : Int) (b : Int) = ((a / b : Nat) : Int) := by
  cases a <;> cases b <;> simp [Int.fdiv]

/-- Helper: `Int.tdiv` on nonnegative casts equals `Nat` division. -/
private theorem natCast_tdiv (a b : Nat) :
    Int.tdiv (a : Int) (b : Int) = ((a / b : Nat) : Int) := by
  cases a <;> cases b <;> rfl

/-- Helper: `Int.fdiv` on negative cast `-(a : Int)` (`a ≥ 1`) by `P > 0`. -/
private theorem int_fdiv_neg_add_one {a P q : Nat} (hP : 0 < P)
    (hlo : q * P < a) (hhi : a ≤ (q + 1) * P) :
    Int.fdiv (-(a : Int)) (P : Int) + 1 = -(q : Int) := by
  have hdiv : (a - 1) / P = q := by
    apply nat_div_eq_of_bounds hP
    · omega
    · have : (q + 1) * P = q * P + P := Nat.succ_mul q P
      omega
  cases a with
  | zero => omega
  | succ k =>
    cases P with
    | zero => omega
    | succ P' =>
      simp only [Nat.succ_sub_one] at hdiv
      have hneg : -((Nat.succ k : Nat) : Int) = Int.negSucc k := rfl
      rw [hneg]
      have hf : Int.fdiv (Int.negSucc k) ((Nat.succ P' : Nat) : Int) = Int.negSucc (k / Nat.succ P') := rfl
      rw [hf, hdiv]
      omega

/-- Helper: `n * (d * M) = n * P + (d * M - P) * n` when `P ≤ d * M`. -/
private theorem nat_mul_decomp {n d M P : Nat} (hlo : P ≤ d * M) :
    n * (d * M) = n * P + (d * M - P) * n := by
  calc n * (d * M)
      = n * (P + (d * M - P)) := by rw [Nat.add_sub_of_le hlo]
    _ = n * P + n * (d * M - P) := Nat.mul_add n P (d * M - P)
    _ = n * P + (d * M - P) * n := by rw [Nat.mul_comm n (d * M - P)]

/-- 1a. Unsigned division by power of two `2^s` equals logical right shift. -/
theorem udiv_pow2_sound (n s : Nat) :
    n >>> s = n / (2 ^ s) := by
  simp [Nat.shiftRight_eq_div_pow]

/-- 1b. Unsigned remainder by power of two `2^s` equals `n - (n / 2^s) * 2^s`. -/
theorem urem_pow2_sound (n s : Nat) :
    n % (2 ^ s) = n - (n / (2 ^ s)) * (2 ^ s) := by
  have h := Nat.div_add_mod n (2 ^ s)
  have hm : (n / (2 ^ s)) * (2 ^ s) = (2 ^ s) * (n / (2 ^ s)) := Nat.mul_comm _ _
  omega

/-- 2a. Large unsigned divisor (`d > 2^63`, `n < 2^64`): quotient is `1` iff `n ≥ d`, else `0`. -/
theorem udiv_big_sound (n d : Nat) (hn : n < 2 ^ 64) (hd : d > 2 ^ 63) :
    n / d = if n ≥ d then 1 else 0 := by
  split
  · rename_i hge
    have hd_pos : 0 < d := by omega
    apply nat_div_eq_of_bounds hd_pos <;> omega
  · rename_i hlt
    exact Nat.div_eq_of_lt (by omega)

/-- 2b. Large unsigned divisor remainder: `n % d = if n ≥ d then n - d else n`. -/
theorem urem_big_sound (n d : Nat) (hn : n < 2 ^ 64) (hd : d > 2 ^ 63) :
    n % d = if n ≥ d then n - d else n := by
  have hq := udiv_big_sound n d hn hd
  have hdm := Nat.div_add_mod n d
  rw [hq] at hdm
  split at hdm <;> split <;> omega

/-- 3. Universal Unsigned Magic-Multiplier Soundness Theorem:
    If `d ≥ 1`, `P ≥ 1`, `d * M ≥ P`, and `(d * M - P) * n < P`,
    then `(n * M) / P = n / d` for EVERY `n : Nat`. -/
theorem udiv_magic_sound (d M P n : Nat)
    (hd : 0 < d) (hP : 0 < P)
    (hlo : P ≤ d * M)
    (hhi : (d * M - P) * n < P) :
    (n * M) / P = n / d := by
  let q := n / d
  let rem := n % d
  have hdiv : d * q + rem = n := Nat.div_add_mod n d
  have hrem_lt : rem < d := Nat.mod_lt n hd
  have hlower : q * P ≤ n * M := by
    have h1 : q * P ≤ q * (d * M) := Nat.mul_le_mul_left q hlo
    have h2 : q * (d * M) = (d * q) * M := by
      rw [← Nat.mul_assoc, Nat.mul_comm q d]
    have h3 : (d * q) * M ≤ n * M := Nat.mul_le_mul_right M (by omega)
    omega
  have hupper_d : d * (n * M) < d * ((q + 1) * P) := by
    have hlhs : d * (n * M) = n * (d * M) := by
      rw [← Nat.mul_assoc, Nat.mul_comm d n, Nat.mul_assoc]
    have hexp : n * (d * M) = n * P + (d * M - P) * n := nat_mul_decomp hlo
    have hn_le : n + 1 ≤ d * (q + 1) := by
      have : d * (q + 1) = d * q + d := Nat.mul_succ d q
      omega
    have hnp : n * P + P = (n + 1) * P := (Nat.succ_mul n P).symm
    have hstep1 : n * (d * M) < (n + 1) * P := by omega
    have hstep2 : (n + 1) * P ≤ (d * (q + 1)) * P := Nat.mul_le_mul_right P hn_le
    have hrhs : (d * (q + 1)) * P = d * ((q + 1) * P) := Nat.mul_assoc d (q + 1) P
    omega
  have hupper : n * M < (q + 1) * P := Nat.lt_of_mul_lt_mul_left hupper_d
  exact nat_div_eq_of_bounds hP hlower hupper

/-- 4a. Overflow-free half-sum identity for `add_ind = true` (`M_full = B + m`, `m < B`):
    `t = (n * m) / B` satisfies `t ≤ n` and `t + (n - t) / 2 = (n * (B + m)) / (2 * B)`. -/
theorem udiv_magic_add_mid (n m B : Nat) (hB : 0 < B) (hm : m < B) :
    let t := (n * m) / B
    t ≤ n ∧ t + (n - t) / 2 = (n * (B + m)) / (2 * B) := by
  intro t
  have ht_le : t ≤ n := by
    have h1 : n * m ≤ n * B := Nat.mul_le_mul_left n (Nat.le_of_lt hm)
    have h2 : (n * m) / B ≤ (n * B) / B := Nat.div_le_div_right h1
    rw [Nat.mul_div_cancel _ hB] at h2
    exact h2
  refine ⟨ht_le, ?_⟩
  have hsum : t + (n - t) / 2 = (n + t) / 2 := by
    have h1 : n + t = (n - t) + t * 2 := by omega
    rw [h1, Nat.add_mul_div_right _ _ (by omega : 0 < 2)]
    omega
  rw [hsum]
  have hstep : (n * (B + m)) / (2 * B) = ((n * (B + m)) / B) / 2 := by
    rw [Nat.mul_comm 2 B, Nat.div_div_eq_div_mul]
  rw [hstep]
  have hexp : (n * (B + m)) / B = n + (n * m) / B := by
    rw [Nat.mul_add, Nat.add_comm (n * B) (n * m), Nat.add_mul_div_right _ _ hB, Nat.add_comm]
  rw [hexp]

/-- 4b. Full 64-bit `udiv_magic_add` soundness: combining `udiv_magic_add_mid` + `udiv_magic_sound`. -/
theorem udiv_magic_add_sound (d m s n : Nat)
    (hd : 0 < d) (hs : 1 ≤ s)
    (hm : m < 2 ^ 64)
    (hlo : 2 ^ (64 + s) ≤ d * (2 ^ 64 + m))
    (hhi : (d * (2 ^ 64 + m) - 2 ^ (64 + s)) * n < 2 ^ (64 + s)) :
    let t := (n * m) / (2 ^ 64)
    (t + (n - t) / 2) / (2 ^ (s - 1)) = n / d := by
  intro t
  have hB : 0 < 2 ^ 64 := by omega
  have hmid := (udiv_magic_add_mid n m (2 ^ 64) hB hm).2
  change t + (n - t) / 2 = (n * (2 ^ 64 + m)) / (2 * 2 ^ 64) at hmid
  rw [hmid, Nat.div_div_eq_div_mul]
  have hpow : 2 * 2 ^ 64 * 2 ^ (s - 1) = 2 ^ (64 + s) := by
    have h1 : 2 * 2 ^ 64 = 2 ^ 65 := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h1, ← Nat.pow_add]
    congr 1
    omega
  rw [hpow]
  exact udiv_magic_sound d (2 ^ 64 + m) (2 ^ (64 + s)) n hd (Nat.pow_pos (by omega)) hlo hhi

/-- 5. Unsigned remainder from exact quotient: `n - (n / d) * d = n % d`. -/
theorem urem_from_udiv_sound (n d : Nat) :
    n - (n / d) * d = n % d := by
  have h := Nat.div_add_mod n d
  have hm : (n / d) * d = d * (n / d) := Nat.mul_comm _ _
  omega

/-- 6a. Signed division by `INT64_MIN` (`-2^63`): quotient is `1` iff `n = -2^63`, else `0`. -/
theorem sdiv_int_min_sound (n : Int) (hlo : -(2 ^ 63 : Int) ≤ n) (hhi : n < 2 ^ 63) :
    Int.tdiv n (-(2 ^ 63 : Int)) = if n = -(2 ^ 63 : Int) then 1 else 0 := by
  split
  · rename_i heq
    rw [heq]
    decide
  · rename_i hne
    cases n with
    | ofNat k =>
      simp only [Int.ofNat_eq_natCast] at *
      have hk : k < 2 ^ 63 := by omega
      have hstep : Int.tdiv (k : Int) (-(2 ^ 63 : Int)) = -((k / 2 ^ 63 : Nat) : Int) := rfl
      rw [hstep, Nat.div_eq_of_lt hk]
      rfl
    | negSucc k =>
      have hk : k + 1 < 2 ^ 63 := by omega
      have hstep : Int.tdiv (Int.negSucc k) (-(2 ^ 63 : Int)) = (((k + 1) / 2 ^ 63 : Nat) : Int) := rfl
      rw [hstep, Nat.div_eq_of_lt hk]
      rfl

/-- 6b. Signed division by negative divisor: `tdiv n (-d) = -(tdiv n d)`. -/
theorem sdiv_neg_divisor_sound (n d : Int) :
    Int.tdiv n (-d) = -(Int.tdiv n d) := by
  exact Int.tdiv_neg n d

/-- 6c. Signed division by positive power of two `2^s` (`1 ≤ s`):
    `Int.fdiv (n + if n < 0 then 2^s - 1 else 0) (2^s) = Int.tdiv n (2^s)`. -/
theorem sdiv_pow2_sound (n : Int) (s : Nat) (_hs : 1 ≤ s) :
    Int.fdiv (n + if n < 0 then ((2 ^ s : Nat) : Int) - 1 else 0) ((2 ^ s : Nat) : Int)
      = Int.tdiv n ((2 ^ s : Nat) : Int) := by
  let P := 2 ^ s
  have hP : 0 < P := Nat.pow_pos (by omega)
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast]
    have hnn : ¬((k : Int) < 0) := by omega
    simp only [hnn, ↓reduceIte, Int.add_zero]
    rw [natCast_fdiv, natCast_tdiv]
  | negSucc k =>
    have hlt : (Int.negSucc k : Int) < 0 := by omega
    simp only [hlt, ↓reduceIte]
    let a := k + 1
    have hns : (Int.negSucc k : Int) = -(a : Int) := by omega
    rw [hns]
    have htdiv : Int.tdiv (-(a : Int)) (P : Int) = -((a / P : Nat) : Int) := by
      rw [Int.neg_tdiv, natCast_tdiv]
    rw [htdiv]
    by_cases hle : a ≤ P - 1
    · have hdiv0 : a / P = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv0]
      have hnat : -(a : Int) + ((P : Int) - 1) = (((P - 1 - a) : Nat) : Int) := by omega
      rw [hnat, natCast_fdiv, Nat.div_eq_of_lt (by omega)]
      rfl
    · have hgt : P ≤ a := by omega
      let b := a - (P - 1)
      have hb_eq : -(a : Int) + ((P : Int) - 1) = -(b : Int) := by omega
      rw [hb_eq]
      have hb1 : 1 ≤ b := by omega
      have hb_div : (b - 1) / P + 1 = a / P := by
        have h1 : a = (b - 1) + P := by omega
        rw [h1, Nat.add_div_right _ hP]
      have hbm : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
      obtain ⟨m, hm⟩ := hbm
      have hpm : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
      obtain ⟨P', hP'⟩ := hpm
      rw [hm] at hb_div ⊢
      have hsub1 : (m + 1) - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub1] at hb_div
      have hneg : -((m + 1 : Nat) : Int) = Int.negSucc m := rfl
      rw [hneg]
      have hPf : Int.fdiv (Int.negSucc m) (P : Int) = Int.negSucc (m / P) := by
        rw [hP']; rfl
      rw [hPf]
      omega

/-- 7. Universal Signed Positive-Divisor Magic Soundness (`d ≥ 3`):
    Matches `divconst_verify_s64_cert` (`DIVC_S64_MAGIC`):
    `r = d * M - P ≥ 1` and `r * 2^63 ≤ P` implies for EVERY `n ∈ [-2^63, 2^63 - 1]`,
    `Int.fdiv (n * M) P + (if n < 0 then 1 else 0) = Int.tdiv n d`! -/
theorem sdiv_magic_pos_sound (d M P : Nat) (n : Int)
    (hd : 3 ≤ d) (hP : 0 < P) (hM : 0 < M)
    (hr_pos : P < d * M)
    (hr_hi : (d * M - P) * (2 ^ 63) ≤ P)
    (hn_lo : -(2 ^ 63 : Int) ≤ n) (hn_hi : n < 2 ^ 63) :
    Int.fdiv (n * (M : Int)) (P : Int) + (if n < 0 then 1 else 0) = Int.tdiv n (d : Int) := by
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast] at *
    have hnn : ¬((k : Int) < 0) := by omega
    simp only [hnn, ↓reduceIte, Int.add_zero]
    have hk_lt : k < 2 ^ 63 := by omega
    have hhi : (d * M - P) * k < P := by
      have hr1 : 0 < d * M - P := by omega
      have h1 : (d * M - P) * k < (d * M - P) * (2 ^ 63) := Nat.mul_lt_mul_of_pos_left hk_lt hr1
      omega
    have hq := udiv_magic_sound d M P k (by omega) hP (by omega) hhi
    have hmul : (k : Int) * (M : Int) = ((k * M : Nat) : Int) := by rfl
    rw [hmul, natCast_fdiv, natCast_tdiv, hq]
  | negSucc j =>
    have hlt : (Int.negSucc j : Int) < 0 := by omega
    simp only [hlt, ↓reduceIte]
    let k := j + 1
    have hns : (Int.negSucc j : Int) = -(k : Int) := by omega
    have hk_le : k ≤ 2 ^ 63 := by omega
    rw [hns]
    have hmul : -(k : Int) * (M : Int) = -((k * M : Nat) : Int) := by
      rw [Int.neg_mul]; rfl
    rw [hmul]
    have htdiv : Int.tdiv (-(k : Int)) (d : Int) = -((k / d : Nat) : Int) := by
      rw [Int.neg_tdiv, natCast_tdiv]
    rw [htdiv]
    let q := k / d
    let rem := k % d
    have hdiv : d * q + rem = k := Nat.div_add_mod k d
    have hrem_lt : rem < d := Nat.mod_lt k (by omega)
    have hlo : q * P < k * M := by
      by_cases hq0 : q = 0
      · rw [hq0, Nat.zero_mul]
        exact Nat.mul_pos (by omega) hM
      · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
        have h1 : q * P < q * (d * M) := Nat.mul_lt_mul_of_pos_left hr_pos hq1
        have h2 : q * (d * M) = (d * q) * M := by rw [← Nat.mul_assoc, Nat.mul_comm q d]
        have h3 : (d * q) * M ≤ k * M := Nat.mul_le_mul_right M (by omega)
        omega
    have hhi_d : d * (k * M) ≤ d * ((q + 1) * P) := by
      have hlhs : d * (k * M) = k * (d * M) := by
        rw [← Nat.mul_assoc, Nat.mul_comm d k, Nat.mul_assoc]
      have hexp : k * (d * M) = k * P + (d * M - P) * k := nat_mul_decomp (by omega)
      have hkr : (d * M - P) * k ≤ P := by
        have h1 : (d * M - P) * k ≤ (d * M - P) * (2 ^ 63) := Nat.mul_le_mul_left _ hk_le
        omega
      have hk_le_dq : k + 1 ≤ d * (q + 1) := by
        have : d * (q + 1) = d * q + d := Nat.mul_succ d q
        omega
      have hkp : k * P + P = (k + 1) * P := (Nat.succ_mul k P).symm
      have hstep2 : (k + 1) * P ≤ (d * (q + 1)) * P := Nat.mul_le_mul_right P hk_le_dq
      have hrhs : (d * (q + 1)) * P = d * ((q + 1) * P) := Nat.mul_assoc d (q + 1) P
      omega
    have hhi : k * M ≤ (q + 1) * P := Nat.le_of_mul_le_mul_left hhi_d (by omega)
    exact int_fdiv_neg_add_one hP hlo hhi

/-- 8. Universal Signed Negative-Divisor Magic Soundness (`d = -a`, `a ≥ 3`):
    Matches `divconst_verify_s64_cert` (`DIVC_S64_NEG_MAGIC`):
    `r = a * M - P ≥ 1` and STRICT `r * 2^63 < P` implies for EVERY `n ∈ [-2^63, 2^63 - 1]`,
    `Int.fdiv (n * -(M : Int)) P + (if n > 0 then 1 else 0) = Int.tdiv n (-(a : Int))`! -/
theorem sdiv_magic_neg_sound (a M P : Nat) (n : Int)
    (ha : 3 ≤ a) (hP : 0 < P) (hM : 0 < M)
    (hr_pos : P < a * M)
    (hr_hi : (a * M - P) * (2 ^ 63) < P)
    (hn_lo : -(2 ^ 63 : Int) ≤ n) (hn_hi : n < 2 ^ 63) :
    Int.fdiv (n * -(M : Int)) (P : Int) + (if 0 < n then 1 else 0) = Int.tdiv n (-(a : Int)) := by
  cases n with
  | ofNat k =>
    cases k with
    | zero =>
      simp
    | succ j =>
      simp only [Int.ofNat_eq_natCast] at *
      have hpos : (0 : Int) < ((j + 1 : Nat) : Int) := by omega
      simp only [hpos, ↓reduceIte]
      let m := j + 1
      have hmul : (m : Int) * -(M : Int) = -((m * M : Nat) : Int) := by
        rw [Int.mul_neg]; rfl
      rw [hmul]
      have htdiv : Int.tdiv (m : Int) (-(a : Int)) = -((m / a : Nat) : Int) := by
        rw [Int.tdiv_neg, natCast_tdiv]
      rw [htdiv]
      let q := m / a
      let rem := m % a
      have hdiv : a * q + rem = m := Nat.div_add_mod m a
      have hrem_lt : rem < a := Nat.mod_lt m (by omega)
      have hm_le : m ≤ 2 ^ 63 := by omega
      have hlo : q * P < m * M := by
        by_cases hq0 : q = 0
        · rw [hq0, Nat.zero_mul]; exact Nat.mul_pos (by omega) hM
        · have h1 : q * P < q * (a * M) := Nat.mul_lt_mul_of_pos_left hr_pos (Nat.pos_of_ne_zero hq0)
          have h2 : q * (a * M) = (a * q) * M := by rw [← Nat.mul_assoc, Nat.mul_comm q a]
          have h3 : (a * q) * M ≤ m * M := Nat.mul_le_mul_right M (by omega)
          omega
      have hhi_a : a * (m * M) ≤ a * ((q + 1) * P) := by
        have hlhs : a * (m * M) = m * (a * M) := by
          rw [← Nat.mul_assoc, Nat.mul_comm a m, Nat.mul_assoc]
        have hexp : m * (a * M) = m * P + (a * M - P) * m := nat_mul_decomp (by omega)
        have hmr : (a * M - P) * m ≤ P := by
          have h1 : (a * M - P) * m ≤ (a * M - P) * (2 ^ 63) := Nat.mul_le_mul_left _ hm_le
          omega
        have hm_le_aq : m + 1 ≤ a * (q + 1) := by
          have : a * (q + 1) = a * q + a := Nat.mul_succ a q
          omega
        have hmp : m * P + P = (m + 1) * P := (Nat.succ_mul m P).symm
        have hstep2 : (m + 1) * P ≤ (a * (q + 1)) * P := Nat.mul_le_mul_right P hm_le_aq
        have hrhs : (a * (q + 1)) * P = a * ((q + 1) * P) := Nat.mul_assoc a (q + 1) P
        omega
      have hhi : m * M ≤ (q + 1) * P := Nat.le_of_mul_le_mul_left hhi_a (by omega)
      exact int_fdiv_neg_add_one hP hlo hhi
  | negSucc j =>
    have hnpos : ¬((0 : Int) < Int.negSucc j) := by omega
    simp only [hnpos, ↓reduceIte, Int.add_zero]
    let k := j + 1
    have hns : (Int.negSucc j : Int) = -(k : Int) := by omega
    have hk_le : k ≤ 2 ^ 63 := by omega
    rw [hns]
    have hmul : -(k : Int) * -(M : Int) = ((k * M : Nat) : Int) := by
      rw [Int.neg_mul_neg]; rfl
    rw [hmul]
    have htdiv : Int.tdiv (-(k : Int)) (-(a : Int)) = ((k / a : Nat) : Int) := by
      rw [Int.neg_tdiv, Int.tdiv_neg, Int.neg_neg, natCast_tdiv]
    rw [htdiv]
    have hhi : (a * M - P) * k < P := by
      have h1 : (a * M - P) * k ≤ (a * M - P) * (2 ^ 63) := Nat.mul_le_mul_left _ hk_le
      omega
    have hq := udiv_magic_sound a M P k (by omega) hP (by omega) hhi
    rw [natCast_fdiv, hq]

/-- 9. Signed remainder from exact truncated quotient: `n - (tdiv n d) * d = tmod n d`. -/
theorem srem_from_sdiv_sound (n d : Int) :
    n - (Int.tdiv n d) * d = Int.tmod n d := by
  have h := Int.mul_tdiv_add_tmod n d
  have hm : (Int.tdiv n d) * d = d * (Int.tdiv n d) := Int.mul_comm _ _
  omega

end KovaDivConst
