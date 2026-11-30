import Mathlib

/-!
Cut L-goldbach-cut-2276839cf0087a74f28b2de2: the hypotheses `Real.exp 100 < x1` and
`x1 ≤ (10 : ℝ) ^ 19` are incompatible, because `exp 100 = 2.688… × 10 ^ 43 > 10 ^ 19`.

We certify `10 ^ 19 < exp 100` from the crude bound `log 10 = log 2 + log 5 ≤ 1 + 4 = 5`
(via `Real.log_le_sub_one_of_pos`) and `Real.exp_nat_mul`; then `19 * log 10 ≤ 95 < 100`
and monotonicity of `exp` finish.  Hence the quantified statement is vacuous.

Method adapted from the accepted sibling cut proof
`Conjectures.Cuts.Taskdfe482a663785ad3c547448c` (10 ^ 15 < exp 100).
-/

namespace Conjectures.Cuts.Task2276839cf0087a74f28b2de2_aux

private lemma ten19_lt_exp100 : (10 : ℝ) ^ (19 : ℕ) < Real.exp (100 : ℝ) := by
  have h10 : (0 : ℝ) < 10 := by norm_num
  have hlog10 : Real.log (10 : ℝ) ≤ 5 := by
    have hfac : (10 : ℝ) = 2 * 5 := by norm_num
    rw [hfac, Real.log_mul (by norm_num) (by norm_num)]
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have h5 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    linarith
  have hmul : (19 : ℕ) * Real.log (10 : ℝ) ≤ (95 : ℝ) := by
    have hcast : (19 : ℕ) * Real.log (10 : ℝ) = (19 : ℝ) * Real.log (10 : ℝ) := by
      push_cast
      ring
    rw [hcast]
    have hstep := mul_le_mul_of_nonneg_left hlog10 (by norm_num : (0 : ℝ) ≤ 19)
    linarith
  have hpow : Real.exp ((19 : ℕ) * Real.log (10 : ℝ)) = (10 : ℝ) ^ (19 : ℕ) := by
    have h := Real.exp_nat_mul (Real.log (10 : ℝ)) 19
    rw [Real.exp_log h10] at h
    exact h
  have hlt : Real.exp ((19 : ℕ) * Real.log (10 : ℝ)) < Real.exp (100 : ℝ) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith

end Conjectures.Cuts.Task2276839cf0087a74f28b2de2_aux

theorem Conjectures.Cuts.Task2276839cf0087a74f28b2de2 :
    ∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → (10 : ℝ) ^ (15 : ℕ) < x1 → ∑ x5 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x5 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x5) + (1 : ℝ) / ↑↑x5)) + 6836e-9 / Real.log x1 := by
  intro x1 h1 h2 _h3
  exact absurd h1
    (not_lt_of_ge (le_trans h2 (le_of_lt Conjectures.Cuts.Task2276839cf0087a74f28b2de2_aux.ten19_lt_exp100)))
