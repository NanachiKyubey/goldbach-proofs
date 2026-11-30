import GBLinnikTransferWeights

namespace GBLinnikTransfer

theorem firstAxis_exponent_lower :
    (1932604030326/10^12:ℝ) ^ 128 ≤ Real.exp ((29/20:ℝ)*(84293/100000)*69) := by
  have h := Real.sum_le_exp_of_nonneg (x:= (168670293/256000000:ℝ)) (by norm_num) 12
  have hn : (1932604030326/10^12:ℝ) ≤
      ∑ i ∈ Finset.range 12, (168670293/256000000:ℝ)^i / i.factorial := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hh := pow_le_pow_left₀
    (show (0:ℝ) ≤ 1932604030326/10^12 by norm_num) (hn.trans h) 128
  rw [← Real.exp_nat_mul] at hh
  convert hh using 2; norm_num

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem firstAxis_numeric_chernoff :
    ((27033780573442160934969300477903580419817974445218 : ℝ) / ((2:ℝ)^80 * (2:ℝ)^12)) *
      Real.exp (-((29/20:ℝ)*(84293/100000)*69)) ≤
      (25817/20000000000000000000:ℝ) := by
  have hp : (0:ℝ) < (1932604030326/10^12:ℝ)^128 := by positivity
  rw [Real.exp_neg]
  refine (mul_le_mul_of_nonneg_left
    ((inv_le_inv₀ (by positivity) hp).mpr firstAxis_exponent_lower) (by positivity)).trans ?_
  norm_num

theorem firstAxis_budget (S₂ : ℝ) (h0 : 0 < S₂) (h1 : S₂ ≤ 1162472306262327) :
    (25817/20000000000000000000:ℝ) ≤
      (350/1411:ℝ)*Real.exp (9/5) / S₂ := by
  have h := Real.sum_le_exp_of_nonneg (x := (9/5:ℝ)) (by norm_num) 16
  have hh : (6049647463764/10^12:ℝ) ≤ ∑ i ∈ Finset.range 16, (9/5:ℝ)^i / i.factorial := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  apply (le_div_iff₀ h0).mpr
  calc
    _ ≤ (25817/20000000000000000000:ℝ)*1162472306262327 :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ ≤ (350/1411:ℝ)*(6049647463764/10^12) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (hh.trans h) (by norm_num)

#print axioms firstAxis_numeric_chernoff
#print axioms firstAxis_budget
end GBLinnikTransfer
