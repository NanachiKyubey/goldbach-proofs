import Mathlib

-- child 1 zh: 上侧单边界：在同一区间上，误差表达式的被减项减去减项至多为该误差常数乘以平方根项。
-- child 1 en: Upper one-sided bound: on the same range, the first term of the error expression minus the second is at most the error constant times the square root term.
-- child 2 zh: 下侧单边界：同一区间上，减项减去被减项至多为该误差常数乘以平方根项。
-- child 2 en: Lower one-sided bound: on the same range, the second term minus the first is at most the error constant times the square root term.

theorem Conjectures.Cuts.Cutfe4860ccfc86cd1d33f57512
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (17 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (17 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (17 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 hlo hhi
  have b1 := h₁ x1 hlo hhi
  have b2 := h₂ x1 hlo hhi
  exact abs_le.mpr ⟨by linarith, b1⟩
