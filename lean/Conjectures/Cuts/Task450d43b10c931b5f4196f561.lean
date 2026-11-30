import Mathlib

/-!
# L-goldbach-cut-450d43b10c931b5f4196f561

The side conditions of this cut are contradictory: they ask simultaneously for
`Real.exp 100 < x1` and `x1 ≤ 10 ^ 25`, while `exp 100 > 10 ^ 25`.

Indeed `10 < exp 4` (from the decimal bound `exp 1 > 2.7182818283`, whose fourth power
exceeds `10`), and raising that strict inequality to the 25-th power gives
`10 ^ 25 < (exp 4) ^ 25 = exp (25 * 4) = exp 100`.  Hence the quantified statement holds
vacuously for every `x1 : ℝ`, and no analytic input on the Mertens sum is needed.
-/

namespace Conjectures.Cuts.Task450d43b10c931b5f4196f561_aux

/-- `10 < exp 4`, from the accepted decimal lower bound for `exp 1`. -/
lemma ten_lt_exp_four : (10 : ℝ) < Real.exp 4 := by
  have he : Real.exp (4 : ℝ) = Real.exp 1 ^ (4 : ℕ) := by
    have h : (4 : ℝ) = (4 : ℕ) * (1 : ℝ) := by norm_num
    rw [h, Real.exp_nat_mul]
  have hb : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  calc (10 : ℝ) < (2.7182818283 : ℝ) ^ (4 : ℕ) := by norm_num
    _ < Real.exp 1 ^ (4 : ℕ) := pow_lt_pow_left₀ hb (by norm_num) (by norm_num)
    _ = Real.exp (4 : ℝ) := he.symm

/-- The upper cut `10 ^ 25` lies below `exp 100`: the range of the cut is empty. -/
lemma exp_hundred_gt_ten25 : (10 : ℝ) ^ (25 : ℕ) < Real.exp 100 := by
  have he : Real.exp 4 ^ (25 : ℕ) = Real.exp (100 : ℝ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  calc (10 : ℝ) ^ (25 : ℕ) < Real.exp 4 ^ (25 : ℕ) :=
        pow_lt_pow_left₀ ten_lt_exp_four (by norm_num) (by norm_num)
    _ = Real.exp (100 : ℝ) := he

end Conjectures.Cuts.Task450d43b10c931b5f4196f561_aux

theorem Conjectures.Cuts.Task450d43b10c931b5f4196f561 :
    ∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (10 : ℝ) ^ (19 : ℕ) < x1 → (10 : ℝ) ^ (15 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (25 : ℕ) → ∑ x6 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x6 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x6) + (1 : ℝ) / ↑↑x6)) + 6836e-9 / Real.log x1 := by
  intro x1 h1 _ _ h4
  exact absurd (le_trans h1.le h4)
    (not_le_of_gt Conjectures.Cuts.Task450d43b10c931b5f4196f561_aux.exp_hundred_gt_ten25)
