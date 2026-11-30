import Mathlib

/-!
# Refutation of L-goldbach-cut-3da9c76ac63b7e4dd713adec

The assigned statement is

  ∀ (x1 : ℝ), (3000 : ℝ) ≤ Real.log x1 →
    |Chebyshev.psi x1 - x1| ≤
      379.6 * (Real.log x1 / 5.573412) ^ (152 / 100 : ℝ) *
        Real.exp (-(1.89 * √(Real.log x1 / 5.573412))) * x1

The intended mathematical content is Platt–Trudgian (2021), Theorem 1, Table 1, row X = 3000,
which is a bound for *positive* x.  As formalised the hypothesis only constrains `|x1|`, because
Mathlib's `Real.log` is the logarithm of the absolute value off `0` (`Real.log_neg_eq_log`):
for `x1 = -exp 3000` we have `Real.log x1 = 3000`, so the hypothesis holds.  But then
`Chebyshev.psi x1 = 0` (the sum `∑ n ∈ Ioc 0 ⌊x1⌋₊, Λ n` is empty since `⌊x1⌋₊ = 0`), so the
left-hand side is `exp 3000 > 0`, while every factor of the right-hand side except `x1` is
positive, so the right-hand side is *negative*.  The inequality therefore fails, and the
statement as written is false.

This file proves the negation of the recorded statement, copied verbatim.
-/

namespace Conjectures.Cuts.Task3da9c76ac63b7e4dd713adec_aux

/-- The hypothesis of the cut is satisfied at the negative point `x1 = -exp 3000`. -/
theorem hyp_holds : (3000 : ℝ) ≤ Real.log (-(Real.exp 3000)) := by
  rw [Real.log_neg_eq_log, Real.log_exp]

/-- At that point the Chebyshev function vanishes: `⌊x1⌋₊ = 0`. -/
theorem psi_neg : Chebyshev.psi (-(Real.exp 3000)) = 0 := by
  apply Chebyshev.psi_eq_zero_of_le_one
  have : (0 : ℝ) < Real.exp 3000 := Real.exp_pos _
  linarith

/-- The multiplicative factor in front of `x1` is positive at that point. -/
theorem factor_pos :
    0 < 379.6 * (Real.log (-(Real.exp 3000)) / 5.573412) ^ (152 / 100 : ℝ) *
      Real.exp (-(1.89 * √(Real.log (-(Real.exp 3000)) / 5.573412))) := by
  have hlog : Real.log (-(Real.exp 3000)) = 3000 := by
    rw [Real.log_neg_eq_log, Real.log_exp]
  rw [hlog]
  positivity

theorem refutation :
    ¬ (∀ (x1 : ℝ), (3000 : ℝ) ≤ Real.log x1 →
      |Chebyshev.psi x1 - x1| ≤
        379.6 * (Real.log x1 / 5.573412) ^ (152 / 100 : ℝ) *
          Real.exp (-(1.89 * √(Real.log x1 / 5.573412))) * x1) := by
  intro h
  have hbound := h (-(Real.exp 3000)) hyp_holds
  rw [psi_neg] at hbound
  have hxneg : (-(Real.exp 3000) : ℝ) < 0 := by
    have : (0 : ℝ) < Real.exp 3000 := Real.exp_pos _
    linarith
  have hrhs : 379.6 * (Real.log (-(Real.exp 3000)) / 5.573412) ^ (152 / 100 : ℝ) *
      Real.exp (-(1.89 * √(Real.log (-(Real.exp 3000)) / 5.573412))) * (-(Real.exp 3000)) < 0 :=
    mul_neg_of_pos_of_neg factor_pos hxneg
  have hlhs : (0 : ℝ) < |(0 : ℝ) - -(Real.exp 3000)| := by
    have hsub : (0 : ℝ) - -(Real.exp 3000) = Real.exp 3000 := by ring
    rw [hsub, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_pos _
  linarith

end Conjectures.Cuts.Task3da9c76ac63b7e4dd713adec_aux

open Conjectures.Cuts.Task3da9c76ac63b7e4dd713adec_aux in
theorem Conjectures.Cuts.Refuteb3394fd73bf172bf17be6e76 : ¬ (∀ (x1 : ℝ), (3000 : ℝ) ≤ Real.log x1 → |Chebyshev.psi x1 - x1| ≤ 379.6 * (Real.log x1 / 5.573412) ^ (152 / 100 : ℝ) * Real.exp (-(1.89 * √(Real.log x1 / 5.573412))) * x1) := by
  first
  | exact Conjectures.Cuts.Task3da9c76ac63b7e4dd713adec_aux.refutation
  | exact Conjectures.Cuts.Task3da9c76ac63b7e4dd713adec_aux.factor_pos
  | exact Conjectures.Cuts.Task3da9c76ac63b7e4dd713adec_aux.psi_neg
  | exact Conjectures.Cuts.Task3da9c76ac63b7e4dd713adec_aux.hyp_holds
