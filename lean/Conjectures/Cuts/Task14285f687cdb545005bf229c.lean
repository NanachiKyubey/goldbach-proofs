import Mathlib

/-!
# L-goldbach-cut-14285f687cdb545005bf229c

Mertens lower tail on the range `Real.exp 100 < x1 ≤ 10 ^ 15`.

The two side conditions are incompatible: `10 ^ 15 = exp (15 · log 10) ≤ exp 75 < exp 100`
(`log 2 ≤ 1` and `log 5 ≤ 4` from `Real.log_le_sub_one_of_pos`).  Hence the quantified
statement is vacuous.

Method adapted from the sibling cut proof of this route
(`Conjectures.Cuts.Taskdfe482a663785ad3c547448c`, w356).
-/

namespace Conjectures.Cuts.Task14285f687cdb545005bf229c_aux

lemma ten_pow_fifteen_lt_exp_hundred : (10 : ℝ) ^ (15 : ℕ) < Real.exp (100 : ℝ) := by
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
    linarith
  have hlog5 : Real.log 5 ≤ 4 := by
    have h := Real.log_le_sub_one_of_pos (x := (5 : ℝ)) (by norm_num)
    linarith
  have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    have h : (10 : ℝ) = 2 * 5 := by norm_num
    rw [h, Real.log_mul (by norm_num) (by norm_num)]
  have h75 : (15 : ℕ) * Real.log 10 ≤ 75 := by
    push_cast
    linarith
  have hpow : (10 : ℝ) ^ (15 : ℕ) = Real.exp ((15 : ℕ) * Real.log 10) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  calc (10 : ℝ) ^ (15 : ℕ) = Real.exp ((15 : ℕ) * Real.log 10) := hpow
    _ ≤ Real.exp 75 := Real.exp_le_exp.mpr h75
    _ < Real.exp 100 := Real.exp_lt_exp.mpr (by norm_num)

end Conjectures.Cuts.Task14285f687cdb545005bf229c_aux

theorem Conjectures.Cuts.Task14285f687cdb545005bf229c :
    ∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) →
      Real.log (Real.log x1) +
          (Real.eulerMascheroniConstant +
            ∑' (x4 : Nat.Primes),
              (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) -
          2964e-9 / Real.log x1 ≤
        ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 := by
  intro x1 hx1 hx2
  exact absurd (lt_of_lt_of_le hx1 hx2)
    (not_lt_of_ge
      (le_of_lt
        Conjectures.Cuts.Task14285f687cdb545005bf229c_aux.ten_pow_fifteen_lt_exp_hundred))
