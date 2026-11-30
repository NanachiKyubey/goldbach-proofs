import Mathlib

-- child 1 zh: 误差非负的退化分支，左端非正，界自动成立。
-- child 2 zh: 误差为负的核心分支。

theorem Conjectures.Cuts.Cut5c7adcb8bdf67480c55f3d5a
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → 0 ≤ Chebyshev.psi x1 - x1 → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → Chebyshev.psi x1 - x1 < 0 → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x1 h1 h2
  by_cases h : 0 ≤ Chebyshev.psi x1 - x1
  · exact h₁ x1 h1 h2 h
  · have hneg : Chebyshev.psi x1 - x1 < 0 := lt_of_not_ge h
    exact h₂ x1 h1 h2 hneg
