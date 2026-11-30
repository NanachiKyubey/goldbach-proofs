import Mathlib

-- child 1 zh: 在 x ≥ 10^19 且 log x ≤ 3000 上证明 ψ 误差的单侧上界。
-- child 1 en: Prove the upper one-sided psi error bound on the transition range.
-- child 2 zh: 在 x ≥ 10^19 且 log x ≤ 3000 上证明 ψ 误差的单侧下界。
-- child 2 en: Prove the lower one-sided psi error bound on the transition range.

theorem Conjectures.Cuts.Cut9c156b8ebfb60a9d8849758e
    (hUpper : ∀ x : ℝ, (10 : ℝ) ^ 19 ≤ x → Real.log x ≤ 3000 →
      Chebyshev.psi x - x ≤ 875e-9 * x / Real.log x)
    (hLower : ∀ x : ℝ, (10 : ℝ) ^ 19 ≤ x → Real.log x ≤ 3000 →
      -(875e-9 * x / Real.log x) ≤ Chebyshev.psi x - x) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (3000 : ℝ) → |Chebyshev.psi x1 - x1| ≤ 875e-9 * x1 / Real.log x1) := by
  intro x hx hlog
  exact abs_le.mpr ⟨hLower x hx hlog, hUpper x hx hlog⟩
