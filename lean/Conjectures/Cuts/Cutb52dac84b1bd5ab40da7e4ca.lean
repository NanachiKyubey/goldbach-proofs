import Mathlib

-- child 1 zh: 对数下半段 log x ≤ 750 的 psi 单侧上界。
-- child 2 zh: 对数上半段 750 ≤ log x ≤ 1500 的同一上界。

theorem Conjectures.Cuts.Cutb52dac84b1bd5ab40da7e4ca
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (1500 : ℝ) → Real.log x1 ≤ (750 : ℝ) → Chebyshev.psi x1 - x1 ≤ 875e-9 * x1 / Real.log x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (1500 : ℝ) → (750 : ℝ) ≤ Real.log x1 → Chebyshev.psi x1 - x1 ≤ 875e-9 * x1 / Real.log x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (1500 : ℝ) → Chebyshev.psi x1 - x1 ≤ 875e-9 * x1 / Real.log x1) := by
  intro x1 h1 h2
  by_cases h : Real.log x1 ≤ (750 : ℝ)
  · exact h₁ x1 h1 h2 h
  · have hge : (750 : ℝ) ≤ Real.log x1 := by
      by_contra hc
      push_neg at hc
      exact h hc.le
    exact h₂ x1 h1 h2 hge
