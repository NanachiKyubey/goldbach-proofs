import Mathlib

/-!
# Refutation of L-goldbach-cut-cbbd8fea636abeb4544db0f9

The assigned statement is

  ∀ (x1 : ℝ), (10000 : ℝ) ≤ Real.log x1 →
    |Chebyshev.theta x1 - x1| ≤
      9.40 * x1 * (Real.log x1).rpow 1.515 *
        Real.exp (-0.8274 * (Real.log x1).rpow (1 / 2 : ℝ))

The intended content is the Johnston–Yang theta estimate, a bound for *positive* x.  As
formalised the hypothesis constrains only `|x1|`, because Mathlib's `Real.log` is the
logarithm of the absolute value off `0` (`Real.log_neg_eq_log`): for `x1 = -exp 10000` we
have `Real.log x1 = 10000`, so the hypothesis holds.  But `Chebyshev.theta x1 = 0` there
(the sum over `Ioc 0 ⌊x1⌋₊` is empty since `⌊x1⌋₊ = 0`), so the left-hand side is
`exp 10000 > 0`, while every factor of the right-hand side except `x1` is positive, so the
right-hand side is negative.  The inequality fails: the statement as written is false.

This file proves the negation of the recorded statement, copied verbatim.
-/

namespace Conjectures.Cuts.Taskcbbd8fea636abeb4544db0f9_aux

/-- The hypothesis of the cut is satisfied at the negative point `x1 = -exp 10000`. -/
theorem hyp_holds : (10000 : ℝ) ≤ Real.log (-(Real.exp 10000)) := by
  rw [Real.log_neg_eq_log, Real.log_exp]

/-- At that point the Chebyshev function vanishes. -/
theorem theta_neg : Chebyshev.theta (-(Real.exp 10000)) = 0 := by
  apply Chebyshev.theta_eq_zero_of_le_one
  have : (0 : ℝ) < Real.exp 10000 := Real.exp_pos _
  linarith

/-- The power factor is positive at that point. -/
theorem rpow_pos :
    0 < (Real.log (-(Real.exp 10000))).rpow 1.515 := by
  have hlog : Real.log (-(Real.exp 10000)) = 10000 := by
    rw [Real.log_neg_eq_log, Real.log_exp]
  rw [hlog]
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- The exponential factor is positive at that point. -/
theorem exp_pos :
    0 < Real.exp (-0.8274 * (Real.log (-(Real.exp 10000))).rpow (1 / 2 : ℝ)) :=
  Real.exp_pos _

theorem refutation :
    ¬ (∀ (x1 : ℝ), (10000 : ℝ) ≤ Real.log x1 →
      |Chebyshev.theta x1 - x1| ≤
        9.40 * x1 * (Real.log x1).rpow 1.515 *
          Real.exp (-0.8274 * (Real.log x1).rpow (1 / 2 : ℝ))) := by
  intro h
  have hbound := h (-(Real.exp 10000)) hyp_holds
  rw [theta_neg] at hbound
  have hcoef : (9.40 : ℝ) * (-(Real.exp 10000)) < 0 := by
    have : (0 : ℝ) < Real.exp 10000 := Real.exp_pos _
    nlinarith
  have hrhs : (9.40 : ℝ) * (-(Real.exp 10000)) *
      (Real.log (-(Real.exp 10000))).rpow 1.515 *
      Real.exp (-0.8274 * (Real.log (-(Real.exp 10000))).rpow (1 / 2 : ℝ)) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hcoef rpow_pos) exp_pos
  have hlhs : 0 < |(0 : ℝ) - (-(Real.exp 10000))| := by
    apply abs_pos.mpr
    have : (0 : ℝ) < Real.exp 10000 := Real.exp_pos _
    linarith
  linarith [hbound, hrhs, hlhs]

end Conjectures.Cuts.Taskcbbd8fea636abeb4544db0f9_aux

open Conjectures.Cuts.Taskcbbd8fea636abeb4544db0f9_aux in
theorem Conjectures.Cuts.Refutebd0d6cba9a1762f9d160d87b : ¬ (∀ (x1 : ℝ), (10000 : ℝ) ≤ Real.log x1 → |Chebyshev.theta x1 - x1| ≤ 9.40 * x1 * (Real.log x1).rpow 1.515 * Real.exp (-0.8274 * (Real.log x1).rpow (1 / 2 : ℝ))) := by
  first
  | exact Conjectures.Cuts.Taskcbbd8fea636abeb4544db0f9_aux.refutation
  | exact Conjectures.Cuts.Taskcbbd8fea636abeb4544db0f9_aux.exp_pos
  | exact Conjectures.Cuts.Taskcbbd8fea636abeb4544db0f9_aux.rpow_pos
  | exact Conjectures.Cuts.Taskcbbd8fea636abeb4544db0f9_aux.theta_neg
  | exact Conjectures.Cuts.Taskcbbd8fea636abeb4544db0f9_aux.hyp_holds
