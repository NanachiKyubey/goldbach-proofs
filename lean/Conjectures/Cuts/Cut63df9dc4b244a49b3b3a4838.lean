import Mathlib

-- child 1 zh: 在 x > 2 且 log x ≥ 3000 上证明 θ 误差的单侧上界。
-- child 1 en: Prove the upper one-sided theta error bound on the infinite tail.
-- child 2 zh: 在 x > 2 且 log x ≥ 3000 上证明 θ 误差的单侧下界。
-- child 2 en: Prove the lower one-sided theta error bound on the infinite tail.

theorem Conjectures.Cuts.Cut63df9dc4b244a49b3b3a4838
    (hUpper : ∀ x : ℝ, 2 < x → 3000 ≤ Real.log x →
      Chebyshev.theta x - x ≤ 9e-7 * x / Real.log x)
    (hLower : ∀ x : ℝ, 2 < x → 3000 ≤ Real.log x →
      -(9e-7 * x / Real.log x) ≤ Chebyshev.theta x - x) :
    (∀ x1 > (2 : ℝ), (3000 : ℝ) ≤ Real.log x1 → |Chebyshev.theta x1 - x1| ≤ 9e-7 * x1 / Real.log x1) := by
  intro x hx hlog
  exact abs_le.mpr ⟨hLower x hx hlog, hUpper x hx hlog⟩
