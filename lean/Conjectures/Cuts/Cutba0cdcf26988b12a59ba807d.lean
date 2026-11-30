import Mathlib

-- child 1 zh: 同一结论，仅限参数 x1 ≤ (1 : ℝ) 的情形。
-- child 1 en: The same conclusion restricted to the parameter range x1 <= (1 : ℝ).
-- child 2 zh: 同一结论，仅限参数 x1 > (1 : ℝ) 的情形。
-- child 2 en: The same conclusion restricted to the parameter range x1 > (1 : ℝ).

theorem Conjectures.Cuts.Cutba0cdcf26988b12a59ba807d
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 → ∃ (x7 : ℕ → ℝ), (∀ x8 ∈ Finset.Icc (⌊(↑x5 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, ∀ (x10 : ℕ), x10.Coprime x8 → |∑ x12 ∈ Finset.Icc (1 : ℕ) x5 with x12 % x8 = x10 % x8, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12 - (↑x5 : ℝ) / (↑x8.totient : ℝ)| ≤ x7 x8) ∧ ∑ x8 ∈ Finset.Icc (⌊(↑x5 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, x7 x8 ≤ x3 * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ x1)
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → (1 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 → ∃ (x7 : ℕ → ℝ), (∀ x8 ∈ Finset.Icc (⌊(↑x5 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, ∀ (x10 : ℕ), x10.Coprime x8 → |∑ x12 ∈ Finset.Icc (1 : ℕ) x5 with x12 % x8 = x10 % x8, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12 - (↑x5 : ℝ) / (↑x8.totient : ℝ)| ≤ x7 x8) ∧ ∑ x8 ∈ Finset.Icc (⌊(↑x5 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, x7 x8 ≤ x3 * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ x1) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 → ∃ (x7 : ℕ → ℝ), (∀ x8 ∈ Finset.Icc (⌊(↑x5 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, ∀ (x10 : ℕ), x10.Coprime x8 → |∑ x12 ∈ Finset.Icc (1 : ℕ) x5 with x12 % x8 = x10 % x8, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12 - (↑x5 : ℝ) / (↑x8.totient : ℝ)| ≤ x7 x8) ∧ ∑ x8 ∈ Finset.Icc (⌊(↑x5 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, x7 x8 ≤ x3 * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ x1) := by
  intro x1 hx1
  by_cases hle : x1 ≤ (1 : ℝ)
  · exact h₁ x1 hx1 hle
  · exact h₂ x1 hx1 (not_le.mp hle)
