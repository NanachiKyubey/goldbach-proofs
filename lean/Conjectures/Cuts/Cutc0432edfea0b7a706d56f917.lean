import Mathlib

-- child 1 zh: 误差非正的退化分支，右端非负，界自动成立。
-- child 2 zh: 误差为正的核心分支。

theorem Conjectures.Cuts.Cutc0432edfea0b7a706d56f917
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → 0 < Chebyshev.psi x1 - x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x1 h1 h2
  by_cases h : Chebyshev.psi x1 - x1 ≤ 0
  · exact h₁ x1 h1 h2 h
  · have hpos : 0 < Chebyshev.psi x1 - x1 := lt_of_not_ge h
    exact h₂ x1 h1 h2 hpos
