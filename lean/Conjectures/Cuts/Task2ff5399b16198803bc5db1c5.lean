import Mathlib

namespace Conjectures.Cuts

theorem Task2ff5399b16198803bc5db1c5 :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), Real.exp (10 : ℝ) < x2 → x2 ≤ (10 : ℝ) ^ (8 : ℕ) → x2 ≤ (10 : ℝ) ^ (4 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x6 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 := by
  intro x2 h1 h2 h3 h4
  exfalso
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp : (2.7 : ℝ) ^ (10 : ℕ) < (Real.exp 1) ^ (10 : ℕ) :=
    pow_lt_pow_left₀ he (by positivity) (by norm_num)
  have hrw : Real.exp (10 : ℝ) = (Real.exp 1) ^ (10 : ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  have hq : (10 : ℝ) ^ (4 : ℕ) < (2.7 : ℝ) ^ (10 : ℕ) := by norm_num
  linarith

end Conjectures.Cuts
