import Mathlib

-- child 1 zh: 下半段 10^17 到 10^18 的 psi 误差界。
-- child 2 zh: 上半段 10^18 到 10^19 的 psi 误差界。

theorem Conjectures.Cuts.Cutb903333c6f1c6c88df5f49e0
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 ≤ (10 : ℝ) ^ (18 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → (10 : ℝ) ^ (18 : ℕ) ≤ x1 → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 h1 h2
  by_cases h : x1 ≤ (10 : ℝ) ^ (18 : ℕ)
  · exact h₁ x1 h1 h2 h
  · have hge : (10 : ℝ) ^ (18 : ℕ) ≤ x1 := by
      by_contra hc
      push_neg at hc
      exact h hc.le
    exact h₂ x1 h1 h2 hge
