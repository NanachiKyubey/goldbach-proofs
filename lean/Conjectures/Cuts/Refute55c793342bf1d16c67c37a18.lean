import Mathlib

/-!
# Refutation of L-goldbach-cut-5e9a7492745fc78ca509db0b

The assigned statement ends with `x1 = x8 + x9 * x1` (the parent cut
`L-goldbach-cut-39a7c9bfd1028e263cc3e532` has `x1 = x8 + x9 * x10`; the cut machinery
substituted `x1` for `x10`).  Since `Nat.Prime x9` forces `2 ≤ x9` and `x1 > 0`, the
equation `x1 = x8 + x9 * x1` is impossible in `ℕ`.  Below we exhibit an `x1` that
satisfies all three hypotheses (so the statement is not vacuously true) and derive a
contradiction.
-/

private lemma exp_four_fifths_ge : (22 / 10 : ℝ) ≤ Real.exp (4 / 5 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) 4
  norm_num [Finset.sum_range_succ] at h
  linarith

private lemma exp_nineteen_fifths_ge : (43 : ℝ) ≤ Real.exp (19 / 5 : ℝ) := by
  have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h4 := exp_four_fifths_ge
  have hsplit : Real.exp (19 / 5 : ℝ) = (Real.exp 1) ^ (3 : ℕ) * Real.exp (4 / 5 : ℝ) := by
    have h3 : Real.exp (3 : ℝ) = (Real.exp 1) ^ (3 : ℕ) := by
      simpa using Real.exp_nat_mul (1 : ℝ) 3
    rw [show (19 / 5 : ℝ) = 3 + 4 / 5 by norm_num, Real.exp_add, h3]
  have hp : (2.7182818283 : ℝ) ^ (3 : ℕ) ≤ (Real.exp 1) ^ (3 : ℕ) := by gcongr
  have hpos : (0 : ℝ) ≤ (2.7182818283 : ℝ) ^ (3 : ℕ) := by positivity
  nlinarith [h1, h4, hsplit, hp, hpos]

private lemma exp_fortythree_gt : (4000000000000000020 : ℝ) < Real.exp 43 := by
  have h1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h43 : Real.exp (43 : ℝ) = (Real.exp 1) ^ (43 : ℕ) := by
    simpa using Real.exp_nat_mul (1 : ℝ) 43
  have hp : (2.718 : ℝ) ^ (43 : ℕ) < (Real.exp 1) ^ (43 : ℕ) := by gcongr
  have hnum : (4000000000000000020 : ℝ) < (2.718 : ℝ) ^ (43 : ℕ) := by norm_num
  linarith

theorem refutation :
    ¬ (∀ (x1 : ℕ), (4000000000000000000 : ℕ) < x1 → (30 : ℕ) ∣ x1 →
      ↑x1 < Real.exp (Real.exp (19 / 5 : ℝ)) →
      ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℕ) (x8 : ℕ) (x9 : ℕ) (x10 : ℕ),
        x5 ≠ x8 ∧ (Nat.Prime x5 ∧ Nat.Prime x6 ∧ Nat.Prime x7 ∧ x6 < x7 ∧ ¬x6 ∣ x1 ∧
          x1 < x6 ^ (3 : ℕ) ∧ x1 = x5 + x6 * x7) ∧ Nat.Prime x8 ∧ Nat.Prime x9 ∧
          Nat.Prime x10 ∧ x9 < x10 ∧ ¬x9 ∣ x1 ∧ x1 < x9 ^ (3 : ℕ) ∧
          x1 = x8 + x9 * x1) := by
  intro h
  have hx : (4000000000000000000 : ℕ) < 4000000000000000020 := by norm_num
  have hd : (30 : ℕ) ∣ 4000000000000000020 := by norm_num
  have hb : ((4000000000000000020 : ℕ) : ℝ) < Real.exp (Real.exp (19 / 5 : ℝ)) := by
    have hcast : ((4000000000000000020 : ℕ) : ℝ) = 4000000000000000020 := by norm_num
    rw [hcast]
    exact lt_of_lt_of_le exp_fortythree_gt (Real.exp_le_exp.mpr exp_nineteen_fifths_ge)
  obtain ⟨x5, x6, x7, x8, x9, x10, _, _, _, h9, _, _, _, _, heq⟩ := h _ hx hd hb
  have h2 : 2 ≤ x9 := h9.two_le
  have hmul : x9 * 4000000000000000020 ≤ 1 * 4000000000000000020 := by omega
  have hle : x9 ≤ 1 := Nat.le_of_mul_le_mul_right hmul (by norm_num)
  omega

theorem Conjectures.Cuts.Refute55c793342bf1d16c67c37a18 : ¬ (∀ (x1 : ℕ), (4000000000000000000 : ℕ) < x1 → (30 : ℕ) ∣ x1 → ↑x1 < Real.exp (Real.exp (19 / 5 : ℝ)) → ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℕ) (x8 : ℕ) (x9 : ℕ) (x10 : ℕ), x5 ≠ x8 ∧ (Nat.Prime x5 ∧ Nat.Prime x6 ∧ Nat.Prime x7 ∧ x6 < x7 ∧ ¬x6 ∣ x1 ∧ x1 < x6 ^ (3 : ℕ) ∧ x1 = x5 + x6 * x7) ∧ Nat.Prime x8 ∧ Nat.Prime x9 ∧ Nat.Prime x10 ∧ x9 < x10 ∧ ¬x9 ∣ x1 ∧ x1 < x9 ^ (3 : ℕ) ∧ x1 = x8 + x9 * x1) := by
  first
  | exact refutation
  | exact exp_fortythree_gt
  | exact exp_nineteen_fifths_ge
  | exact exp_four_fifths_ge
