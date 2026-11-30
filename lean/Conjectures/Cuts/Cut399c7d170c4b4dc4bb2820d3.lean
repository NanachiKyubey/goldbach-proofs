import Mathlib

-- child 1 zh: 区间 [10^12, 10^13] 上 psi 的单侧上界，附冗余下界。
-- child 2 zh: 区间 [10^13, 10^14] 上 psi 的单侧上界，附冗余下界。

theorem Conjectures.Cuts.Cut399c7d170c4b4dc4bb2820d3
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (12 : ℕ) ≤ x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (12 : ℕ) ≤ x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (12 : ℕ) ≤ x1) := by
  intro x1 hlo hhi
  by_cases h : x1 ≤ (10 : ℝ) ^ (13 : ℕ)
  · exact h₁ x1 hlo h
  · exact h₂ x1 (le_of_not_ge h) hhi
