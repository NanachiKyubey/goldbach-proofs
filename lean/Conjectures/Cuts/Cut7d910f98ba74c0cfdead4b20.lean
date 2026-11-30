import Mathlib

-- child 1 zh: 同一结论，仅限参数 x1 ≤ (1 : ℝ) 的情形。
-- child 1 en: The same conclusion restricted to the parameter range x1 <= (1 : ℝ).
-- child 2 zh: 同一结论，仅限参数 x1 > (1 : ℝ) 的情形。
-- child 2 en: The same conclusion restricted to the parameter range x1 > (1 : ℝ).

set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Cut7d910f98ba74c0cfdead4b20
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ (1 / 2 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) ^ ((1 : ℝ) - x3))
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → (1 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ (1 / 2 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) ^ ((1 : ℝ) - x3)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ (1 / 2 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) ^ ((1 : ℝ) - x3)) := by
  intro x1 hx1
  by_cases hle : x1 ≤ (1 : ℝ)
  · exact h₁ x1 hx1 hle
  · exact h₂ x1 hx1 (not_le.mp hle)
