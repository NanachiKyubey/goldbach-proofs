import Mathlib

-- child 1 zh: 高段 [10^14, 10^19] 上 ψ 误差的上侧：ψ(x) − x ≤ 0.94√x，来自该高度段零点表的显式公式主项截断。
-- child 1 en: Upper side of the psi error on the high band [10^14, 10^19]: psi(x) − x ≤ 0.94√x, from the explicit-formula truncation against the high-height zero tables.
-- child 2 zh: 同一高段上 ψ 误差的下侧：x − ψ(x) ≤ 0.94√x，来自零点表负向计数与主项下界。
-- child 2 en: Lower side of the same high-band error: x − psi(x) ≤ 0.94√x, from the negative zero count and the main-term lower bound.
theorem Conjectures.Cuts.Cutb1a8b7654d14bb9a04ee11e0
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 h14 h19
  rw [abs_le]
  exact ⟨by linarith [h₂ x1 h14 h19], by linarith [h₁ x1 h14 h19]⟩
