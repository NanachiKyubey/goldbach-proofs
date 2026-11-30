import Mathlib

/-!
# Explicit bounds for harmonic sums

Harmonic sums appear in almost every sieve and circle-method estimate, so this module
collects explicit, fully proved bounds for them.

The main definition is

* `Conjectures.Goldbach.HarmonicBounds_aux.harm n = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)`,

the real-valued `n`-th harmonic number, together with
`Conjectures.Goldbach.HarmonicBounds_aux.harm2 n = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2`.

Lower bounds (`1 ≤ n`, respectively `2 ≤ n`):

* `log_add_one_le_harm : Real.log ((n : ℝ) + 1) ≤ harm n`;
* `one_add_log_add_one_sub_log_two_le_harm : 1 + Real.log ((n : ℝ) + 1) - Real.log 2 ≤ harm n`;
* `log_le_harm : Real.log (n : ℝ) ≤ harm n` for `2 ≤ n`.

Upper bounds:

* `harm_le_log_add_one : harm n ≤ Real.log (n : ℝ) + 1` for `1 ≤ n`;
* `harm_le_log_add_three_halves_sub_log_two : harm n ≤ Real.log (n : ℝ) + 3 / 2 - Real.log 2`
  for `2 ≤ n`; the constant `3 / 2 - Real.log 2` is optimal for `2 ≤ n`, since equality holds
  at `n = 2`;
* `harm_le_log_add_five_sixths`, `harm_le_log_add_eighty_one_hundredths` for `2 ≤ n` and
  `harm_le_log_add_three_quarters` for `3 ≤ n`, obtained from the decimal bounds on
  `Real.log 2` and `Real.log 3` in Mathlib;
* `harm_le_one_add_log_two_mul_add_one_div_three : harm n ≤ 1 + Real.log ((2 * (n : ℝ) + 1) / 3)`
  for `1 ≤ n`, the classical midpoint bound, and its consequence
  `harm_le_log_add_two_thirds_add_inv_three_mul : harm n ≤ Real.log (n : ℝ) + 2 / 3 + 1 / (3 * n)`.

Note that a bound of the shape `harm n ≤ Real.log (n : ℝ) + 1 / 2` is false for every `n`,
because `harm n - Real.log n` decreases to the Euler-Mascheroni constant, which is larger
than `1 / 2`. The lemmas above are the correct sharp replacements.

Weighted and dyadic variants:

* `sum_Icc_inv_le_log_pred` and `log_succ_sub_log_le_sum_Icc_inv`: bounds for a block
  `Finset.Icc a b` of reciprocals;
* `harm2_le_two_sub_inv : harm2 n ≤ 2 - 1 / (n : ℝ)` and `harm2_le_two`;
* `sum_inv_mul_inv_succ : ∑ k ∈ Finset.Icc 1 n, (1 / k) * (1 / (k + 1)) = 1 - 1 / (n + 1)`
  (telescoping);
* `sum_inv_mul_add_one : ∑ k ∈ Finset.Icc 1 n, (1 / k) * (1 / k + 1) = harm2 n + harm n`;
* `sum_Icc_dyadic_le_log_two : ∑ k ∈ Finset.Icc (n + 1) (2 * n), (1 / k) ≤ Real.log 2` and
  `sum_Icc_dyadic_le_log_two_add_inv`, the same bound with the extra term `1 / (n : ℝ)`;
* `sum_mul_inv_le_harm`: domination of a weighted sum with weights in `[0, 1]` by `harm n`.

The main bundled statement is `Conjectures.Goldbach.HarmonicBounds`.
-/

namespace Conjectures.Goldbach.HarmonicBounds_aux

/-- The real-valued `n`-th harmonic number `1 + 1 / 2 + ... + 1 / n`. -/
noncomputable def harm (n : ℕ) : ℝ :=
  Finset.sum (Finset.Icc 1 n) (fun k => (1 : ℝ) / (k : ℝ))

/-- The sum of the first `n` inverse squares. -/
noncomputable def harm2 (n : ℕ) : ℝ :=
  Finset.sum (Finset.Icc 1 n) (fun k => (1 : ℝ) / (k : ℝ) ^ 2)

lemma harm_zero : harm 0 = 0 := by
  simp [harm]

lemma harm_succ (n : ℕ) : harm (n + 1) = harm n + 1 / ((n : ℝ) + 1) := by
  unfold harm
  have hstep := Finset.sum_Icc_succ_top (a := 1) (b := n) (by omega) (fun k => (1 : ℝ) / (k : ℝ))
  rw [hstep]
  push_cast
  ring

lemma harm_one : harm 1 = 1 := by
  have h := harm_succ 0
  rw [harm_zero] at h
  norm_num at h
  exact h

lemma harm_two : harm 2 = 3 / 2 := by
  have h := harm_succ 1
  rw [harm_one] at h
  norm_num at h
  exact h

lemma harm_three : harm 3 = 11 / 6 := by
  have h := harm_succ 2
  rw [harm_two] at h
  norm_num at h
  exact h

lemma harm2_zero : harm2 0 = 0 := by
  simp [harm2]

lemma harm2_succ (n : ℕ) : harm2 (n + 1) = harm2 n + 1 / ((n : ℝ) + 1) ^ 2 := by
  unfold harm2
  have hstep := Finset.sum_Icc_succ_top (a := 1) (b := n) (by omega) (fun k => (1 : ℝ) / (k : ℝ) ^ 2)
  rw [hstep]
  push_cast
  ring

/-- The harmonic numbers are monotone. -/
lemma harm_mono : Monotone harm := by
  refine monotone_nat_of_le_succ (fun n => ?_)
  rw [harm_succ]
  have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

lemma harm_nonneg (n : ℕ) : 0 ≤ harm n := by
  unfold harm
  exact Finset.sum_nonneg (fun k _ => by positivity)

lemma one_le_harm (n : ℕ) (hn : 1 ≤ n) : 1 ≤ harm n := by
  have h := harm_mono hn
  rwa [harm_one] at h

/-- `harm` is the real-valued version of the rational harmonic numbers of Mathlib. -/
lemma harm_eq_harmonic (n : ℕ) : harm n = (harmonic n : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  unfold harm
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [one_div]

/-- Telescoping over `Finset.Icc` with the forward difference. -/
lemma sum_Icc_sub_succ (f : ℕ → ℝ) (a b : ℕ) (h : a ≤ b + 1) :
    Finset.sum (Finset.Icc a b) (fun k => f k - f (k + 1)) = f a - f (b + 1) := by
  induction b with
  | zero =>
    have ha : a = 0 ∨ a = 1 := by omega
    rcases ha with rfl | rfl <;> simp
  | succ b ih =>
    by_cases hab : a ≤ b + 1
    · have hstep := Finset.sum_Icc_succ_top hab (fun k => f k - f (k + 1))
      rw [hstep, ih hab]
      ring
    · have ha : a = b + 2 := by omega
      have hempty : Finset.Icc a (b + 1) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      rw [hempty, ha]
      have hb : b + 1 + 1 = b + 2 := by ring
      rw [hb]
      simp

/-- Telescoping over `Finset.Icc` with the backward difference. -/
lemma sum_Icc_sub_pred (f : ℕ → ℝ) (a b : ℕ) (ha : 1 ≤ a) (h : a ≤ b + 1) :
    Finset.sum (Finset.Icc a b) (fun k => f k - f (k - 1)) = f b - f (a - 1) := by
  induction b with
  | zero =>
    have ha1 : a = 1 := by omega
    subst ha1
    simp
  | succ b ih =>
    by_cases hab : a ≤ b + 1
    · have hstep := Finset.sum_Icc_succ_top hab (fun k => f k - f (k - 1))
      rw [hstep, ih hab]
      have hb : b + 1 - 1 = b := Nat.add_sub_cancel b 1
      rw [hb]
      ring
    · have ha : a = b + 2 := by omega
      have hempty : Finset.Icc a (b + 1) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      rw [hempty, ha]
      have hb : b + 2 - 1 = b + 1 := by omega
      rw [hb]
      simp

/-- The right-endpoint Riemann sum bound for `1 / x`: one step of the logarithm dominates
the reciprocal. -/
lemma inv_le_log_succ_sub_log (k : ℕ) (hk : 1 ≤ k) :
    Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have h1 : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ ((k : ℝ) + 1) / (k : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) hk0.ne'] at h1
  have h2 : ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
    field_simp
    ring
  linarith

/-- The left-endpoint Riemann sum bound for `1 / x`: the reciprocal is dominated by one
step of the logarithm. -/
lemma inv_le_log_sub_log_pred (k : ℕ) (hk : 2 ≤ k) :
    1 / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k : ℝ) - 1) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have h1 : Real.log (((k : ℝ) - 1) / (k : ℝ)) ≤ ((k : ℝ) - 1) / (k : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hk1.ne' hk0.ne'] at h1
  have h2 : ((k : ℝ) - 1) / (k : ℝ) - 1 = -(1 / (k : ℝ)) := by
    field_simp
    ring
  linarith

/-- A block of reciprocals dominates the logarithm of the ratio of its endpoints. -/
lemma log_succ_sub_log_le_sum_Icc_inv (a b : ℕ) (ha : 1 ≤ a) (h : a ≤ b + 1) :
    Real.log ((b : ℝ) + 1) - Real.log (a : ℝ) ≤
      Finset.sum (Finset.Icc a b) (fun k => (1 : ℝ) / (k : ℝ)) := by
  have hsum : Finset.sum (Finset.Icc a b) (fun k => Real.log ((k : ℝ) + 1) - Real.log (k : ℝ))
      ≤ Finset.sum (Finset.Icc a b) (fun k => (1 : ℝ) / (k : ℝ)) := by
    refine Finset.sum_le_sum (fun k hk => ?_)
    rw [Finset.mem_Icc] at hk
    exact inv_le_log_succ_sub_log k (by omega)
  have htel : Finset.sum (Finset.Icc a b) (fun k => Real.log ((k : ℝ) + 1) - Real.log (k : ℝ))
      = Real.log ((b : ℝ) + 1) - Real.log (a : ℝ) := by
    have h := sum_Icc_sub_succ (fun k => Real.log (k : ℝ)) a b h
    simp only [Nat.cast_add, Nat.cast_one] at h
    calc Finset.sum (Finset.Icc a b) (fun k => Real.log ((k : ℝ) + 1) - Real.log (k : ℝ))
        = -(Finset.sum (Finset.Icc a b)
            (fun k => Real.log (k : ℝ) - Real.log ((k : ℝ) + 1))) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          ring
      _ = -(Real.log (a : ℝ) - Real.log ((b : ℝ) + 1)) := by rw [h]
      _ = Real.log ((b : ℝ) + 1) - Real.log (a : ℝ) := by ring
  linarith

/-- A block of reciprocals is dominated by the logarithm of the ratio of its endpoints. -/
lemma sum_Icc_inv_le_log_pred (a b : ℕ) (ha : 2 ≤ a) (h : a ≤ b + 1) :
    Finset.sum (Finset.Icc a b) (fun k => (1 : ℝ) / (k : ℝ)) ≤
      Real.log (b : ℝ) - Real.log ((a - 1 : ℕ) : ℝ) := by
  have hsum : Finset.sum (Finset.Icc a b) (fun k => (1 : ℝ) / (k : ℝ))
      ≤ Finset.sum (Finset.Icc a b)
          (fun k => Real.log (k : ℝ) - Real.log ((k : ℝ) - 1)) := by
    refine Finset.sum_le_sum (fun k hk => ?_)
    rw [Finset.mem_Icc] at hk
    exact inv_le_log_sub_log_pred k (by omega)
  have htel : Finset.sum (Finset.Icc a b) (fun k => Real.log (k : ℝ) - Real.log ((k : ℝ) - 1))
      = Real.log (b : ℝ) - Real.log ((a - 1 : ℕ) : ℝ) := by
    have h := sum_Icc_sub_pred (fun k => Real.log (k : ℝ)) a b (by omega) h
    calc Finset.sum (Finset.Icc a b) (fun k => Real.log (k : ℝ) - Real.log ((k : ℝ) - 1))
        = Finset.sum (Finset.Icc a b)
            (fun k => Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          rw [Finset.mem_Icc] at hk
          rw [Nat.cast_sub (by omega), Nat.cast_one]
      _ = Real.log (b : ℝ) - Real.log ((a - 1 : ℕ) : ℝ) := h
  linarith

/-- Splitting the harmonic sum at `m`. -/
lemma harm_eq_add_sum_Icc (m n : ℕ) (h : m ≤ n) :
    harm n = harm m + Finset.sum (Finset.Icc (m + 1) n) (fun k => (1 : ℝ) / (k : ℝ)) := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    simp [harm]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · simp
    · have hmn : m ≤ n := by omega
      have hab : m + 1 ≤ n + 1 := by omega
      calc harm (n + 1)
          = harm n + 1 / ((n : ℝ) + 1) := harm_succ n
        _ = harm m + Finset.sum (Finset.Icc (m + 1) n) (fun k => (1 : ℝ) / (k : ℝ)) +
              1 / ((n : ℝ) + 1) := by rw [ih hmn]
        _ = harm m + Finset.sum (Finset.Icc (m + 1) (n + 1))
              (fun k => (1 : ℝ) / (k : ℝ)) := by
            rw [Finset.sum_Icc_succ_top hab]
            push_cast
            ring

/-- Lower bound for the harmonic numbers with an arbitrary starting point `m`. -/
lemma harm_add_log_le_harm (m n : ℕ) (h : m ≤ n) :
    harm m + (Real.log ((n : ℝ) + 1) - Real.log ((m : ℝ) + 1)) ≤ harm n := by
  rw [harm_eq_add_sum_Icc m n h]
  have hlog := log_succ_sub_log_le_sum_Icc_inv (m + 1) n (by omega) (by omega)
  have hcast : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hlog
  linarith

/-- Upper bound for the harmonic numbers with an arbitrary starting point `m ≥ 1`. -/
lemma harm_le_harm_add_log (m n : ℕ) (hm : 1 ≤ m) (h : m ≤ n) :
    harm n ≤ harm m + Real.log (n : ℝ) - Real.log (m : ℝ) := by
  rw [harm_eq_add_sum_Icc m n h]
  have hlog := sum_Icc_inv_le_log_pred (m + 1) n (by omega) (by omega)
  have hcast : (((m + 1 - 1 : ℕ) : ℝ)) = (m : ℝ) := by rw [Nat.add_sub_cancel]
  rw [hcast] at hlog
  linarith

/-- `Real.log (n + 1) ≤ harm n` for `1 ≤ n`. -/
lemma log_add_one_le_harm (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((n : ℝ) + 1) ≤ harm n := by
  have h := harm_add_log_le_harm 0 n (by omega)
  rw [harm_zero] at h
  norm_num at h
  exact h

/-- A sharper lower bound: `1 + Real.log (n + 1) - Real.log 2 ≤ harm n`. -/
lemma one_add_log_add_one_sub_log_two_le_harm (n : ℕ) (hn : 1 ≤ n) :
    1 + Real.log ((n : ℝ) + 1) - Real.log 2 ≤ harm n := by
  have h := harm_add_log_le_harm 1 n (by omega)
  rw [harm_one] at h
  norm_num at h
  linarith

/-- `Real.log n ≤ harm n` for `2 ≤ n`. -/
lemma log_le_harm (n : ℕ) (hn : 2 ≤ n) : Real.log (n : ℝ) ≤ harm n := by
  have h := log_add_one_le_harm n (by omega)
  have hmono : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  linarith

/-- `harm n ≤ Real.log n + 1` for `1 ≤ n`. -/
lemma harm_le_log_add_one (n : ℕ) (hn : 1 ≤ n) :
    harm n ≤ Real.log (n : ℝ) + 1 := by
  have h := harm_le_harm_add_log 1 n (by omega) (by omega)
  rw [harm_one] at h
  norm_num at h
  linarith

/-- The sharp elementary upper bound for `2 ≤ n`: `harm n ≤ Real.log n + 3 / 2 - Real.log 2`.
Equality holds at `n = 2`, so the constant cannot be lowered. -/
lemma harm_le_log_add_three_halves_sub_log_two (n : ℕ) (hn : 2 ≤ n) :
    harm n ≤ Real.log (n : ℝ) + 3 / 2 - Real.log 2 := by
  have h := harm_le_harm_add_log 2 n (by omega) (by omega)
  rw [harm_two] at h
  norm_num at h
  linarith

/-- `harm n ≤ Real.log n + 5 / 6` for `2 ≤ n`. -/
lemma harm_le_log_add_five_sixths (n : ℕ) (hn : 2 ≤ n) :
    harm n ≤ Real.log (n : ℝ) + 5 / 6 := by
  have h := harm_le_log_add_three_halves_sub_log_two n hn
  have hlog := Real.log_two_gt_d9
  linarith

/-- `harm n ≤ Real.log n + 81 / 100` for `2 ≤ n`. -/
lemma harm_le_log_add_eighty_one_hundredths (n : ℕ) (hn : 2 ≤ n) :
    harm n ≤ Real.log (n : ℝ) + 81 / 100 := by
  have h := harm_le_log_add_three_halves_sub_log_two n hn
  have hlog := Real.log_two_gt_d9
  linarith

/-- `harm n ≤ Real.log n + 3 / 4` for `3 ≤ n`. -/
lemma harm_le_log_add_three_quarters (n : ℕ) (hn : 3 ≤ n) :
    harm n ≤ Real.log (n : ℝ) + 3 / 4 := by
  have h := harm_le_harm_add_log 3 n (by omega) (by omega)
  rw [harm_three] at h
  norm_num at h
  have hlog := Real.log_three_gt_d9
  linarith

/-- The two-sided sandwich `Real.log n ≤ harm n ≤ Real.log n + 1` for `2 ≤ n`. -/
lemma log_le_harm_le_log_add_one (n : ℕ) (hn : 2 ≤ n) :
    Real.log (n : ℝ) ≤ harm n ∧ harm n ≤ Real.log (n : ℝ) + 1 :=
  ⟨log_le_harm n hn, harm_le_log_add_one n (by omega)⟩

/-- The sum of the first `n` inverse squares is at most `2 - 1 / n`. -/
lemma harm2_le_two_sub_inv : ∀ n : ℕ, 1 ≤ n → harm2 n ≤ 2 - 1 / (n : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro hn
    omega
  | succ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · norm_num [harm2]
    · have ih' := ih hn0
      rw [harm2_succ]
      have hstep : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
        have h2 : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
          field_simp
          ring
        rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast
      linarith

lemma harm2_le_two (n : ℕ) : harm2 n ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [harm2_zero]; norm_num
  · have h := harm2_le_two_sub_inv n hn0
    have : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith

/-- Telescoping: `∑ k ∈ Finset.Icc 1 n, (1 / k) * (1 / (k + 1)) = 1 - 1 / (n + 1)`. -/
lemma sum_inv_mul_inv_succ (n : ℕ) :
    Finset.sum (Finset.Icc 1 n) (fun k => (1 : ℝ) / (k : ℝ) * (1 / ((k : ℝ) + 1))) =
      1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := Finset.sum_Icc_succ_top (a := 1) (b := n) (by omega)
      (fun k => (1 : ℝ) / (k : ℝ) * (1 / ((k : ℝ) + 1)))
    rw [hstep, ih]
    push_cast
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    field_simp
    ring

/-- The related sum with the factor `1 / k + 1` splits into the two harmonic sums. -/
lemma sum_inv_mul_add_one (n : ℕ) :
    Finset.sum (Finset.Icc 1 n) (fun k => (1 : ℝ) / (k : ℝ) * (1 / (k : ℝ) + 1)) =
      harm2 n + harm n := by
  simp only [harm, harm2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

/-- The dyadic block of reciprocals equals a difference of harmonic numbers. -/
lemma sum_Icc_dyadic_eq_harm_sub (n : ℕ) (hn : 1 ≤ n) :
    Finset.sum (Finset.Icc (n + 1) (2 * n)) (fun k => (1 : ℝ) / (k : ℝ)) =
      harm (2 * n) - harm n := by
  have h := harm_eq_add_sum_Icc n (2 * n) (by omega)
  linarith

/-- The dyadic block of reciprocals is at most `Real.log 2`. -/
lemma sum_Icc_dyadic_le_log_two (n : ℕ) (hn : 1 ≤ n) :
    Finset.sum (Finset.Icc (n + 1) (2 * n)) (fun k => (1 : ℝ) / (k : ℝ)) ≤ Real.log 2 := by
  have h := sum_Icc_inv_le_log_pred (n + 1) (2 * n) (by omega) (by omega)
  have hcast : (((n + 1 - 1 : ℕ) : ℝ)) = (n : ℝ) := by rw [Nat.add_sub_cancel]
  rw [hcast] at h
  have hlog : Real.log ((2 * n : ℕ) : ℝ) - Real.log (n : ℝ) = Real.log 2 := by
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    rw [← Real.log_div (by positivity) hn0.ne']
    have h2 : ((2 * n : ℕ) : ℝ) / (n : ℝ) = 2 := by
      push_cast
      field_simp
    rw [h2]
  linarith

/-- The dyadic block of reciprocals is at most `Real.log 2 + 1 / n`. -/
lemma sum_Icc_dyadic_le_log_two_add_inv (n : ℕ) (hn : 1 ≤ n) :
    Finset.sum (Finset.Icc (n + 1) (2 * n)) (fun k => (1 : ℝ) / (k : ℝ)) ≤
      Real.log 2 + 1 / (n : ℝ) := by
  have h := sum_Icc_dyadic_le_log_two n hn
  have hn0 : 0 ≤ 1 / (n : ℝ) := by positivity
  linarith

/-- For `0 ≤ x < 1` the logarithm of `(1 + x) / (1 - x)` is at least `2 * x`. -/
lemma two_mul_le_log_one_add_sub_log_one_sub (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * x ≤ Real.log (1 + x) - Real.log (1 - x) := by
  have hderiv : ∀ t ∈ interior (Set.Ico (0 : ℝ) 1),
      HasDerivAt (fun s : ℝ => Real.log (1 + s) - Real.log (1 - s) - 2 * s)
        (1 / (1 + t) + 1 / (1 - t) - 2) t := by
    intro t ht
    rw [interior_Ico] at ht
    have ht1 : 0 < t := ht.1
    have ht2 : t < 1 := ht.2
    have hne1 : 1 + t ≠ 0 := by linarith
    have hne2 : 1 - t ≠ 0 := by linarith
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
    have hd := ((h1.log hne1).sub (h2.log hne2)).sub ((hasDerivAt_id' t).const_mul 2)
    convert hd using 1
    ring
  have hmono : MonotoneOn (fun t : ℝ => Real.log (1 + t) - Real.log (1 - t) - 2 * t)
      (Set.Ico (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · have hc1 : ContinuousOn (fun t : ℝ => 1 + t) (Set.Ico (0 : ℝ) 1) :=
        continuousOn_const.add continuousOn_id
      have hc2 : ContinuousOn (fun t : ℝ => 1 - t) (Set.Ico (0 : ℝ) 1) :=
        continuousOn_const.sub continuousOn_id
      refine ContinuousOn.sub ?_ (continuousOn_const.mul continuousOn_id)
      exact (hc1.log (fun t ht => by
        have ht' : 0 ≤ t ∧ t < 1 := ht
        have h : (0 : ℝ) < 1 + t := by linarith
        exact h.ne')).sub (hc2.log (fun t ht => by
        have ht' : 0 ≤ t ∧ t < 1 := ht
        have h : (0 : ℝ) < 1 - t := by linarith
        exact h.ne'))
    · exact fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t ht).deriv]
      rw [interior_Ico] at ht
      have ht1 : 0 < t := ht.1
      have ht2 : t < 1 := ht.2
      have hpos1 : 0 < 1 + t := by linarith
      have hpos2 : 0 < 1 - t := by linarith
      have heq : 1 / (1 + t) + 1 / (1 - t) - 2 = 2 * t ^ 2 / ((1 + t) * (1 - t)) := by
        field_simp
        ring
      rw [heq]
      exact div_nonneg (by positivity) (mul_pos hpos1 hpos2).le
  have hle := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hx0, hx1⟩ hx0
  norm_num at hle
  linarith

/-- The midpoint bound for one term: `1 / k ≤ Real.log ((2k + 1) / (2k - 1))`. -/
lemma inv_le_log_two_mul_add_one_div (k : ℕ) (hk : 1 ≤ k) :
    1 / (k : ℝ) ≤ Real.log ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1)) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : (2 : ℝ) * (k : ℝ) ≠ 0 := by positivity
  have ha : (2 * (k : ℝ) + 1) ≠ 0 := by linarith
  have hb : (2 * (k : ℝ) - 1) ≠ 0 := by linarith
  have hx0 : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) := by positivity
  have hx1 : 1 / (2 * (k : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have h := two_mul_le_log_one_add_sub_log_one_sub (1 / (2 * (k : ℝ))) hx0 hx1
  have h2 : 2 * (1 / (2 * (k : ℝ))) = 1 / (k : ℝ) := by
    field_simp [hk2]
  rw [h2] at h
  have h3 : 1 + 1 / (2 * (k : ℝ)) = (2 * (k : ℝ) + 1) / (2 * (k : ℝ)) := by
    field_simp [hk2]
  have h4 : 1 - 1 / (2 * (k : ℝ)) = (2 * (k : ℝ) - 1) / (2 * (k : ℝ)) := by
    field_simp [hk2]
  rw [h3, h4] at h
  have h5 : Real.log ((2 * (k : ℝ) + 1) / (2 * (k : ℝ))) -
      Real.log ((2 * (k : ℝ) - 1) / (2 * (k : ℝ))) =
      Real.log ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1)) := by
    rw [← Real.log_div (div_ne_zero ha hk2) (div_ne_zero hb hk2)]
    congr 1
    rw [div_div, mul_div_cancel₀ _ hk2]
  linarith

/-- The classical midpoint upper bound `harm n ≤ 1 + Real.log ((2n + 1) / 3)`. -/
lemma harm_le_one_add_log_two_mul_add_one_div_three : ∀ n : ℕ, 1 ≤ n →
    harm n ≤ 1 + Real.log ((2 * (n : ℝ) + 1) / 3) := by
  intro n
  induction n with
  | zero =>
    intro hn
    omega
  | succ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [harm_one]
      norm_num
    · have ih' := ih hn0
      rw [harm_succ]
      have hterm := inv_le_log_two_mul_add_one_div (n + 1) (by omega)
      push_cast at hterm
      have hn0r : (0 : ℝ) ≤ (n : ℝ) := by positivity
      have h3 : (3 : ℝ) ≠ 0 := by norm_num
      have hnum : (2 * (n : ℝ) + 1) ≠ 0 := by linarith
      have hden : (2 * ((n : ℝ) + 1) - 1) ≠ 0 := by linarith
      have hnum2 : (2 * ((n : ℝ) + 1) + 1) ≠ 0 := by linarith
      have hlog : Real.log ((2 * (n : ℝ) + 1) / 3) +
          Real.log ((2 * ((n : ℝ) + 1) + 1) / (2 * ((n : ℝ) + 1) - 1)) =
          Real.log ((2 * ((n : ℝ) + 1) + 1) / 3) := by
        rw [← Real.log_mul (div_ne_zero hnum h3) (div_ne_zero hnum2 hden)]
        congr 1
        rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h3 hden) h3]
        ring
      push_cast
      linarith

/-- A uniform improvement of `harm n ≤ Real.log n + 1`:
`harm n ≤ Real.log n + 2 / 3 + 1 / (3n)` for `1 ≤ n`. -/
lemma harm_le_log_add_two_thirds_add_inv_three_mul (n : ℕ) (hn : 1 ≤ n) :
    harm n ≤ Real.log (n : ℝ) + 2 / 3 + 1 / (3 * (n : ℝ)) := by
  have h := harm_le_one_add_log_two_mul_add_one_div_three n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  have hnum : (2 * (n : ℝ) + 1) ≠ 0 := by linarith
  have hsplit : Real.log ((2 * (n : ℝ) + 1) / 3) =
      Real.log ((2 * (n : ℝ) + 1) / (3 * (n : ℝ))) + Real.log (n : ℝ) := by
    rw [← Real.log_mul (div_ne_zero hnum (mul_ne_zero h3 hn0.ne')) hn0.ne']
    congr 1
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hn0.ne']
  have hlog : Real.log ((2 * (n : ℝ) + 1) / (3 * (n : ℝ))) ≤
      1 / (3 * (n : ℝ)) - 1 / 3 := by
    have hy : (0 : ℝ) < (2 * (n : ℝ) + 1) / (3 * (n : ℝ)) := by positivity
    have hle := Real.log_le_sub_one_of_pos hy
    have h1 : (2 * (n : ℝ) + 1) / (3 * (n : ℝ)) = 2 / 3 + 1 / (3 * (n : ℝ)) := by
      rw [add_div, mul_div_mul_right _ _ hn0.ne']
    have h2 : 2 / 3 + 1 / (3 * (n : ℝ)) - 1 = 1 / (3 * (n : ℝ)) - 1 / 3 := by ring
    linarith
  linarith

/-- A weighted sum with weights in `[0, 1]` is non-negative and at most `harm n`. -/
lemma sum_mul_inv_le_harm (n : ℕ) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∀ k, w k ≤ 1) :
    0 ≤ Finset.sum (Finset.Icc 1 n) (fun k => w k * (1 / (k : ℝ))) ∧
      Finset.sum (Finset.Icc 1 n) (fun k => w k * (1 / (k : ℝ))) ≤ harm n := by
  refine ⟨Finset.sum_nonneg (fun k _ => mul_nonneg (hw k) (by positivity)), ?_⟩
  unfold harm
  refine Finset.sum_le_sum (fun k hk => ?_)
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  calc w k * (1 / (k : ℝ)) ≤ 1 * (1 / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (hw1 k) (by positivity)
    _ = 1 / (k : ℝ) := one_mul _

end Conjectures.Goldbach.HarmonicBounds_aux

open Conjectures.Goldbach.HarmonicBounds_aux in
/-- Bundled explicit bounds for harmonic sums. -/
theorem Conjectures.Goldbach.HarmonicBounds :
    Monotone harm ∧
    (∀ n : ℕ, 1 ≤ n → Real.log ((n : ℝ) + 1) ≤ harm n) ∧
    (∀ n : ℕ, 2 ≤ n → Real.log (n : ℝ) ≤ harm n) ∧
    (∀ n : ℕ, 1 ≤ n → harm n ≤ Real.log (n : ℝ) + 1) ∧
    (∀ n : ℕ, 2 ≤ n → harm n ≤ Real.log (n : ℝ) + 5 / 6) ∧
    (∀ n : ℕ, 2 ≤ n → Real.log (n : ℝ) ≤ harm n ∧ harm n ≤ Real.log (n : ℝ) + 1) ∧
    (∀ n : ℕ, 1 ≤ n → harm2 n ≤ 2 - 1 / (n : ℝ)) ∧
    (∀ n : ℕ, Finset.sum (Finset.Icc 1 n) (fun k => (1 : ℝ) / (k : ℝ) * (1 / ((k : ℝ) + 1))) =
      1 - 1 / ((n : ℝ) + 1)) ∧
    (∀ n : ℕ, 1 ≤ n →
      Finset.sum (Finset.Icc (n + 1) (2 * n)) (fun k => (1 : ℝ) / (k : ℝ)) ≤
        Real.log 2 + 1 / (n : ℝ)) := by
  refine ⟨harm_mono, log_add_one_le_harm, log_le_harm, harm_le_log_add_one,
    harm_le_log_add_five_sixths, log_le_harm_le_log_add_one, harm2_le_two_sub_inv,
    sum_inv_mul_inv_succ, sum_Icc_dyadic_le_log_two_add_inv⟩
