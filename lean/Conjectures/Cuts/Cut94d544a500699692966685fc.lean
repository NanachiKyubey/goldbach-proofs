import Mathlib

-- child 1 zh: 下半段 10^9 到 1.5e9 的 psi 下侧误差界。
-- child 2 zh: 上半段 1.5e9 到 2e9 的 psi 下侧误差界。

theorem Conjectures.Cuts.Cut94d544a500699692966685fc
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → x1 ≤ (3 / 2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → (3 / 2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) ≤ x1 → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x1 h1 h2
  by_cases h : x1 ≤ (3 / 2 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
  · exact h₁ x1 h1 h2 h
  · have hge : (3 / 2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) ≤ x1 := by
      by_contra hc
      push_neg at hc
      exact h hc.le
    exact h₂ x1 h1 h2 hge
