import Mathlib

theorem Conjectures.Cuts.Task14a4dab4f245d68841b97ff4 : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ (x5 x6 : ℕ), x4 ≤ x5 → x6 ≤ x5 → (↑x5 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x6 : ℝ) → (↑x5 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x6 : ℝ) → (↑{x11 ∈ Finset.Icc (x5 - x6) x5 | Even x11 ∧ (0 : ℕ) < {x12 ∈ Finset.range (x11 + (1 : ℕ)) | Nat.Prime x12 ∧ Nat.Prime (x11 - x12)}.card ∧ ¬(0 : ℕ) < {x12 ∈ Finset.range (x11 + (1 : ℕ)) | Nat.Prime x12 ∧ Nat.Prime (x11 - x12) ∧ Nat.Prime (x11 - x12 + (6 : ℕ))}.card}.card : ℝ) ≤ x3 * (↑x6 : ℝ) / ((1 : ℝ) + Real.log (↑x5 : ℝ)) ^ (0 : ℕ)) := by
  intro _ε _hε
  refine ⟨2, by norm_num, 1, ?_⟩
  intro X H hX hHX _h1 h2
  -- with exponent zero the bound is the trivial count: the window holds H + 1 integers
  have hXr : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := le_trans (Real.one_le_rpow hXr (by norm_num)) h2
  have hcard : (Finset.Icc (X - H) X).card = H + 1 := by
    rw [Nat.card_Icc]
    omega
  rw [pow_zero, div_one]
  refine le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ?_
  rw [hcard]
  push_cast
  linarith
