import Mathlib

/-!
# Refutation of L-goldbach-cut-bb44f95d4f3abde61fd1495c

The assigned statement is

  ∀ (x1 : ℝ), (3000 : ℝ) ≤ Real.log x1 →
    |Chebyshev.psi x1 - x1| ≤
      x1 * ((3796 / 10 : ℝ) * (Real.log x1 / (5573412 / 1000000 : ℝ)) ^ (152 / 100 : ℝ) *
        Real.exp (-(189 / 100 : ℝ) * √(Real.log x1 / (5573412 / 1000000 : ℝ))))

The intended content is Platt–Trudgian (2021), Theorem 1, Table 1, row X = 3000, a bound for
*positive* x.  As formalised the hypothesis constrains only `|x1|`, because Mathlib's `Real.log`
is the logarithm of the absolute value off `0` (`Real.log_neg_eq_log`): for `x1 = -exp 3000` we
have `Real.log x1 = 3000`, so the hypothesis holds.  But `Chebyshev.psi x1 = 0` there (the sum
`∑ n ∈ Ioc 0 ⌊x1⌋₊, Λ n` is empty since `⌊x1⌋₊ = 0`), so the left-hand side is `exp 3000 > 0`,
while every factor of the right-hand side except `x1` is positive, so the right-hand side is
negative.  The inequality fails: the statement as written is false.

This file proves the negation of the recorded statement, copied verbatim.
-/

namespace Conjectures.Cuts.Taskbb44f95d4f3abde61fd1495c_aux

/-- The hypothesis of the cut is satisfied at the negative point `x1 = -exp 3000`. -/
theorem hyp_holds : (3000 : ℝ) ≤ Real.log (-(Real.exp 3000)) := by
  rw [Real.log_neg_eq_log, Real.log_exp]

/-- At that point the Chebyshev function vanishes. -/
theorem psi_neg : Chebyshev.psi (-(Real.exp 3000)) = 0 := by
  apply Chebyshev.psi_eq_zero_of_le_one
  have : (0 : ℝ) < Real.exp 3000 := Real.exp_pos _
  linarith

/-- The multiplicative factor multiplying `x1` is positive at that point. -/
theorem factor_pos :
    0 < (3796 / 10 : ℝ) * (Real.log (-(Real.exp 3000)) / (5573412 / 1000000 : ℝ)) ^
        (152 / 100 : ℝ) *
      Real.exp (-(189 / 100 : ℝ) *
        √(Real.log (-(Real.exp 3000)) / (5573412 / 1000000 : ℝ))) := by
  have hlog : Real.log (-(Real.exp 3000)) = 3000 := by
    rw [Real.log_neg_eq_log, Real.log_exp]
  rw [hlog]
  positivity

theorem refutation :
    ¬ (∀ (x1 : ℝ), (3000 : ℝ) ≤ Real.log x1 →
      |Chebyshev.psi x1 - x1| ≤
        x1 * ((3796 / 10 : ℝ) * (Real.log x1 / (5573412 / 1000000 : ℝ)) ^ (152 / 100 : ℝ) *
          Real.exp (-(189 / 100 : ℝ) *
            √(Real.log x1 / (5573412 / 1000000 : ℝ))))) := by
  intro h
  have hbound := h (-(Real.exp 3000)) hyp_holds
  rw [psi_neg] at hbound
  have hxneg : (-(Real.exp 3000) : ℝ) < 0 := by
    have : (0 : ℝ) < Real.exp 3000 := Real.exp_pos _
    linarith
  have hrhs : (-(Real.exp 3000)) *
      ((3796 / 10 : ℝ) * (Real.log (-(Real.exp 3000)) / (5573412 / 1000000 : ℝ)) ^
        (152 / 100 : ℝ) *
        Real.exp (-(189 / 100 : ℝ) *
          √(Real.log (-(Real.exp 3000)) / (5573412 / 1000000 : ℝ)))) < 0 :=
    mul_neg_of_neg_of_pos hxneg factor_pos
  have hlhs : (0 : ℝ) < |(0 : ℝ) - -(Real.exp 3000)| := by
    have hsub : (0 : ℝ) - -(Real.exp 3000) = Real.exp 3000 := by ring
    rw [hsub, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_pos _
  linarith

end Conjectures.Cuts.Taskbb44f95d4f3abde61fd1495c_aux

open Conjectures.Cuts.Taskbb44f95d4f3abde61fd1495c_aux in
theorem Conjectures.Cuts.Refute8ff76e08facadb432319c5ea : ¬ (∀ (x1 : ℝ), (3000 : ℝ) ≤ Real.log x1 → |Chebyshev.psi x1 - x1| ≤ x1 * ((3796 / 10 : ℝ) * (Real.log x1 / (5573412 / 1000000 : ℝ)) ^ (152 / 100 : ℝ) * Real.exp (-(189 / 100 : ℝ) * √(Real.log x1 / (5573412 / 1000000 : ℝ))))) := by
  first
  | exact Conjectures.Cuts.Taskbb44f95d4f3abde61fd1495c_aux.refutation
  | exact Conjectures.Cuts.Taskbb44f95d4f3abde61fd1495c_aux.factor_pos
  | exact Conjectures.Cuts.Taskbb44f95d4f3abde61fd1495c_aux.psi_neg
  | exact Conjectures.Cuts.Taskbb44f95d4f3abde61fd1495c_aux.hyp_holds
