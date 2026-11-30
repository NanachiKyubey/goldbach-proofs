import GBLinnikWeilPrimePenaltyInputs

open Finset
namespace GBLinnikWeilPrimePenaltyCheck

theorem floor_exp_V : ⌊Real.exp (V:ℝ)⌋₊ = 90 := by
  have h := GBLinnikWeilExpCertificate.expFromChecked (x := V) (l := 90) (h := 181/2)
    (n := 15) (m := 5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  apply (Nat.floor_eq_iff (Real.exp_pos _).le).2
  constructor
  · exact h.1
  · exact h.2.trans_lt (by norm_num)

def datum (n : ℕ) : Input := data[n]?.getD default

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rows_checked : ∀ i ∈ range 90, ok (i+1) (datum i) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem charge_exact : (∑ i ∈ range 90, (datum i).charge) = 569300021/100000000 := by
  decide +kernel

theorem verified_prime_penalty :
    GBLinnikWeilPrimePenaltyBound.P (V:ℝ) ≤ ((569300021/100000000:ℚ):ℝ) := by
  unfold GBLinnikWeilPrimePenaltyBound.P
  rw [floor_exp_V]
  calc
    _ ≤ ∑ i ∈ range 90, ((datum i).charge:ℝ) := by
      apply sum_le_sum
      intro i hi
      have h := row_valid (Nat.succ_pos i) (rows_checked i hi)
      simpa only [primeVal, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using h
    _ = _ := by rw [← Rat.cast_sum,charge_exact]

theorem verified_target :
    GBLinnikWeilPrimePenaltyBound.P (9/2) ≤ 5.6935 := by
  have h : (V:ℝ) = 9/2 := by norm_num [V]
  rw [← h]
  exact verified_prime_penalty.trans (by norm_num)

#print axioms floor_exp_V
#print axioms rows_checked
#print axioms charge_exact
#print axioms verified_prime_penalty
#print axioms verified_target
end GBLinnikWeilPrimePenaltyCheck
