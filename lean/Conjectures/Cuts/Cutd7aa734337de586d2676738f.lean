import Mathlib

-- child 1 zh: 下半段 10^14 到 10^14.5 的 psi 上侧误差界。
-- child 2 zh: 上半段 10^14.5 到 10^15 的同一上界。

theorem Conjectures.Cuts.Cutd7aa734337de586d2676738f
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → x1 ≤ Real.sqrt 10 * (10 : ℝ) ^ (14 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → Real.sqrt 10 * (10 : ℝ) ^ (14 : ℕ) ≤ x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x1 h1 h2
  by_cases h : x1 ≤ Real.sqrt 10 * (10 : ℝ) ^ (14 : ℕ)
  · exact h₁ x1 h1 h2 h
  · have hge : Real.sqrt 10 * (10 : ℝ) ^ (14 : ℕ) ≤ x1 := by
      by_contra hc
      push_neg at hc
      exact h hc.le
    exact h₂ x1 h1 h2 hge
