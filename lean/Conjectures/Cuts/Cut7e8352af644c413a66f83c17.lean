import Mathlib

-- child 1 zh: 下半段 10^14 到 10^15 的 psi 误差界。
-- child 2 zh: 上半段 10^15 到 10^17 的 psi 误差界。

theorem Conjectures.Cuts.Cut7e8352af644c413a66f83c17
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (17 : ℕ) → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (17 : ℕ) → (10 : ℝ) ^ (15 : ℕ) ≤ x1 → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (17 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 h1 h2
  by_cases h : x1 ≤ (10 : ℝ) ^ (15 : ℕ)
  · exact h₁ x1 h1 h2 h
  · have hge : (10 : ℝ) ^ (15 : ℕ) ≤ x1 := by
      by_contra hc
      push_neg at hc
      exact h hc.le
    exact h₂ x1 h1 h2 hge
