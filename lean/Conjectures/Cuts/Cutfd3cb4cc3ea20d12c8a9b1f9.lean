import Mathlib

-- child 1 zh: 下半段 10^8 到 5e8 的 psi 误差界。
-- child 2 zh: 上半段 5e8 到 1e9 的 psi 误差界。

theorem Conjectures.Cuts.Cutfd3cb4cc3ea20d12c8a9b1f9
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) → (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) ≤ x1 → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x1 h1 h2
  by_cases h : x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ)
  · exact h₁ x1 h1 h2 h
  · have hge : (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) ≤ x1 := by
      by_contra hc
      push_neg at hc
      exact h hc.le
    exact h₂ x1 h1 h2 hge
