import Mathlib

/-!
# L-goldbach-cut-921f8d68b348fbcdf32ea9ff

Premise 1/2 of a cut of `L-goldbach-cut-75a92d36732d0daee7a8d532`.

The third hypothesis already gives `θ(x) − x ≤ 0`, while the target right-hand side
`9e-7 * x / log x` is nonnegative because `9e-7 > 0`, `x > 2 > 0` and `log x ≥ 3000 > 0`.
Hence the conclusion follows by transitivity.
-/

namespace Conjectures.Cuts.Task921f8d68b348fbcdf32ea9ff_aux

lemma rhs_nonneg (x1 : ℝ) (hx : (2 : ℝ) < x1) (hlog : (3000 : ℝ) ≤ Real.log x1) :
    (0 : ℝ) ≤ 9e-7 * x1 / Real.log x1 := by
  have hlogpos : (0 : ℝ) < Real.log x1 := by linarith
  have hxpos : (0 : ℝ) < x1 := by linarith
  have hc : (0 : ℝ) ≤ 9e-7 := by norm_num
  exact div_nonneg (mul_nonneg hc hxpos.le) hlogpos.le

end Conjectures.Cuts.Task921f8d68b348fbcdf32ea9ff_aux

theorem Conjectures.Cuts.Task921f8d68b348fbcdf32ea9ff :
    ∀ (x1 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → Chebyshev.theta x1 - x1 ≤ (0 : ℝ) → Chebyshev.theta x1 - x1 ≤ 9e-7 * x1 / Real.log x1 := by
  intro x1 hx hlog htheta
  have h := Conjectures.Cuts.Task921f8d68b348fbcdf32ea9ff_aux.rhs_nonneg x1 hx hlog
  linarith
