import Mathlib

-- child 1 zh: 过渡段低半段（10^19 ≤ x，log x ≤ 1500）上，ψ 误差的上侧显式界成立。
-- child 1 en: The upper-side explicit psi error bound holds on the lower transition range, x >= 10^19 and log x <= 1500.
-- child 2 zh: 同一区间上，ψ 误差的下侧显式界成立。
-- child 2 en: The lower-side explicit psi error bound holds on the same transition range, x >= 10^19 and log x <= 1500.

theorem Conjectures.Cuts.Cut9b6ee9c2448e16ace298c4b7
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (1500 : ℝ) → Chebyshev.psi x1 - x1 ≤ 875e-9 * x1 / Real.log x1)
    (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (1500 : ℝ) → x1 - Chebyshev.psi x1 ≤ 875e-9 * x1 / Real.log x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (1500 : ℝ) → |Chebyshev.psi x1 - x1| ≤ 875e-9 * x1 / Real.log x1) := by
  intro x1 hx hlog
  have hu : Chebyshev.psi x1 - x1 ≤ 875e-9 * x1 / Real.log x1 := h1 x1 hx hlog
  have hl : -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1 := by
    have h2' := h2 x1 hx hlog
    linarith
  exact abs_le.mpr ⟨hl, hu⟩
