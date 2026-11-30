import Mathlib

theorem Conjectures.Cuts.Task819bd008a78ee0f6d991f17d : (∀ (x1 : ℝ), (0 : ℝ) < x1 → (1 : ℝ) < x1 → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x8 : ℝ) → (↑x8 : ℝ) < (↑x7 : ℝ) ^ (1 / 2 : ℝ) → (↑{x13 ∈ Finset.Icc (x7 - x8) x7 | (4 : ℕ) ≤ x13 ∧ Even x13 ∧ ∀ x14 ∈ Finset.range (x13 + (1 : ℕ)), ¬(Nat.Prime x14 ∧ Nat.Prime (x13 - x14))}.card : ℝ) ≤ x5 * (↑x8 : ℝ) ^ ((1 : ℝ) - x4)) := by
  intro ε hε hlarge
  refine ⟨1 / 2, 1, by norm_num, by norm_num, by norm_num, 1, ?_⟩
  intro X H hX hHX hlo _hhi
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hpow : (X : ℝ) ≤ (X : ℝ) ^ ((7 / 120 : ℝ) + ε) := by
    calc
      (X : ℝ) = (X : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hXR (by linarith)
  have hHXr : (H : ℝ) ≤ X := by exact_mod_cast hHX
  exact False.elim ((not_lt_of_ge (hHXr.trans hpow)) hlo)
