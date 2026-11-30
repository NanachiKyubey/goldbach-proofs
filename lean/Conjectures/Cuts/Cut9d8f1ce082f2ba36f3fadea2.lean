import Mathlib

-- child 1 zh: 误差非正（psi x ≤ x）的退化分支，此时右端非负，界自动成立。
-- child 2 zh: 误差为正的核心分支。

theorem Conjectures.Cuts.Cut9d8f1ce082f2ba36f3fadea2
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) → 0 < Chebyshev.psi x1 - x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x1 h1 h2
  by_cases h : Chebyshev.psi x1 - x1 ≤ 0
  · exact h₁ x1 h1 h2 h
  · have hpos : 0 < Chebyshev.psi x1 - x1 := lt_of_not_ge h
    exact h₂ x1 h1 h2 hpos
