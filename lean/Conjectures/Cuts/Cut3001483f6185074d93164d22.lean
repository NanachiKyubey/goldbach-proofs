import Mathlib

-- child 1 zh: 在区间 [10^10, 5*10^12] 上证明同一条 psi 单侧上界。
-- child 1 en: The same one-sided psi bound on [10^10, 5*10^12].
-- child 2 zh: 在区间 [5*10^12, 10^15] 上证明同一条 psi 单侧上界。
-- child 2 en: The same one-sided psi bound on [5*10^12, 10^15].

theorem Conjectures.Cuts.Cut3001483f6185074d93164d22
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (5 : ℝ) * 10 ^ (12 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * Real.sqrt x1)
    (h₂ : ∀ (x1 : ℝ), (5 : ℝ) * 10 ^ (12 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * Real.sqrt x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * Real.sqrt x1) := by
  intro x1 hx1 hx2
  by_cases h : x1 ≤ (5 : ℝ) * 10 ^ (12 : ℕ)
  · exact h₁ x1 hx1 h
  · push_neg at h
    exact h₂ x1 (le_of_lt h) hx2
