import Mathlib

-- child 1 zh: 对数幂指数为零的一支：例外计数被 2 倍窗长直接控制。
-- child 1 en: The zero log-power case, where the exceptional count is controlled by twice the window length.
-- child 2 zh: 对数幂指数至少为一的一支：其余全部情形。
-- child 2 en: The remaining case, where the log-power exponent is at least one.

theorem Conjectures.Cuts.Cut009c553b26ca07fdd4a62bdc
    (hzero : (∀ (x1 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x1 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x8 : ℝ) → (↑x7 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x8 : ℝ) → (↑x7 : ℝ) ^ (2 / 3 : ℝ) < (↑x8 : ℝ) → (↑{x14 ∈ Finset.Icc (x7 - x8) x7 | Even x14 ∧ ¬(0 : ℕ) < {x15 ∈ Finset.range (x14 + (1 : ℕ)) | Nat.Prime x15 ∧ Nat.Prime (x14 - x15) ∧ Nat.Prime (x14 - x15 + (6 : ℕ))}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ 0))
    (hpos : (∀ (x1 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x1 → ∀ (k : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x8 : ℝ) → (↑x7 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x8 : ℝ) → (↑x7 : ℝ) ^ (2 / 3 : ℝ) < (↑x8 : ℝ) → (↑{x14 ∈ Finset.Icc (x7 - x8) x7 | Even x14 ∧ ¬(0 : ℕ) < {x15 ∈ Finset.range (x14 + (1 : ℕ)) | Nat.Prime x15 ∧ Nat.Prime (x14 - x15) ∧ Nat.Prime (x14 - x15 + (6 : ℕ))}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ (k + 1))) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x1 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x8 : ℝ) → (↑x7 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x8 : ℝ) → (↑x7 : ℝ) ^ (2 / 3 : ℝ) < (↑x8 : ℝ) → (↑{x14 ∈ Finset.Icc (x7 - x8) x7 | Even x14 ∧ ¬(0 : ℕ) < {x15 ∈ Finset.range (x14 + (1 : ℕ)) | Nat.Prime x15 ∧ Nat.Prime (x14 - x15) ∧ Nat.Prime (x14 - x15 + (6 : ℕ))}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4) := by
  intro x1 hx1 hx1' x4
  rcases x4 with _ | k
  · exact hzero x1 hx1 hx1'
  · exact hpos x1 hx1 hx1' k
