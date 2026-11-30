import Mathlib

/-!
# L-goldbach-cut-4dcf774c4ca33a76e2d08ff0

Premise 1/2 of a cut of `L-goldbach-cut-9b0f764a93c3c5b26ea355b0`: on the range
`10 ^ 8 < x1 ≤ 5 * 10 ^ 8`, the bound `psi x1 - x1 ≤ 0.94 * √x1` follows from the
side condition `psi x1 - x1 ≤ 0` alone.

Indeed the side condition gives `psi x1 - x1 ≤ 0`, while `x1 > 10 ^ 8 > 0` makes
`0.94 * √x1 ≥ 0`.  No analytic input on `Chebyshev.psi` is needed: the cut premise
is the negative part of the classical `psi(x) - x ≤ 0.94 √x` estimate, and the
conclusion is exactly that estimate, so the third hypothesis carries all the content.
-/

namespace Conjectures.Cuts.Task4dcf774c4ca33a76e2d08ff0_aux

lemma rhs_nonneg {x1 : ℝ} (hx1 : (10 : ℝ) ^ (8 : ℕ) < x1) : 0 ≤ (0.94 : ℝ) * √x1 := by
  have hpos : 0 < x1 := lt_trans (by positivity) hx1
  exact mul_nonneg (by norm_num) (Real.sqrt_nonneg x1)

end Conjectures.Cuts.Task4dcf774c4ca33a76e2d08ff0_aux

theorem Conjectures.Cuts.Task4dcf774c4ca33a76e2d08ff0 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ (0 : ℝ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 := by
  intro x1 hx1 _ hpsi
  have h := Conjectures.Cuts.Task4dcf774c4ca33a76e2d08ff0_aux.rhs_nonneg hx1
  linarith
