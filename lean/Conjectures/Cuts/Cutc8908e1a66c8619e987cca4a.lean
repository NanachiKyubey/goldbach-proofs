import Mathlib

-- child 1 zh: 下半段 1e6 到 1e7 的 psi 下侧误差界。
-- child 2 zh: 上半段 1e7 到 1e8 的 psi 下侧误差界。

theorem Conjectures.Cuts.Cutc8908e1a66c8619e987cca4a
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → x1 ≤ (10 : ℝ) ^ (7 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → (10 : ℝ) ^ (7 : ℕ) ≤ x1 → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x1 h1 h2
  by_cases h : x1 ≤ (10 : ℝ) ^ (7 : ℕ)
  · exact h₁ x1 h1 h2 h
  · have hge : (10 : ℝ) ^ (7 : ℕ) ≤ x1 := by
      by_contra hc
      push_neg at hc
      exact h hc.le
    exact h₂ x1 h1 h2 hge
