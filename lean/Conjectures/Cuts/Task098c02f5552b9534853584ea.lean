import Mathlib

theorem Conjectures.Cuts.Task098c02f5552b9534853584ea : (∀ (x1 : ℝ), (0 : ℝ) < x1 → (1 : ℝ) < x1 → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x8 : ℝ) → (↑x8 : ℝ) < (↑x7 : ℝ) ^ (1 / 2 : ℝ) → (↑{x13 ∈ Finset.Icc (x7 - x8) x7 | Even x13 ∧ ¬(0 : ℕ) < {x14 ∈ Finset.range (x13 + (1 : ℕ)) | Nat.Prime x14 ∧ Nat.Prime (x13 - x14)}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) ^ ((1 : ℝ) - x4)) := by
  intro ε _hε hlarge
  refine ⟨1 / 2, 1, by norm_num, by norm_num, by norm_num, 1, ?_⟩
  intro X H hX _hHX hlo hhi
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hpow : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (X : ℝ) ^ ((7 / 120 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hXR (by linarith)
  exact False.elim ((not_lt_of_ge (hpow.trans hlo)) hhi)
