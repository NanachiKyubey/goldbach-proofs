import Mathlib
import Conjectures.Goldbach.MertensSmallRangeCert

namespace Conjectures.Cuts.Taskb7023769b47ba6306ba240bf_aux

theorem exp_ten_le_ten_pow_twelve : Real.exp (10 : ℝ) ≤ (10 : ℝ) ^ (12 : ℕ) := by
  have h1 : Real.exp (10 : ℝ) = (Real.exp 1) ^ (10 : ℕ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h1]
  calc
    (Real.exp 1) ^ (10 : ℕ) ≤ (3 : ℝ) ^ (10 : ℕ) :=
      pow_le_pow_left₀ (by positivity) Real.exp_one_lt_three.le _
    _ ≤ (10 : ℝ) ^ (12 : ℕ) := by norm_num

end Conjectures.Cuts.Taskb7023769b47ba6306ba240bf_aux

theorem Conjectures.Cuts.Taskb7023769b47ba6306ba240bf : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); have x2 : ℝ → ℝ := fun (x2 : ℝ) => 2964e-9 / Real.log x2; have x3 : ℝ → ℝ := fun (x3 : ℝ) => if x3 > (10 : ℝ) ^ (12 : ℕ) then 6836e-9 / Real.log x3 else if Real.log x3 > (10 : ℝ) then (2 : ℝ) / (√x3 * Real.log x3) else if Real.log x3 > 8.9 then 1614e-6 else (1 : ℝ); (0.261497 ≤ x1 ∧ x1 ≤ 0.261498) ∧ ∀ (x4 : ℝ), (2 : ℝ) ≤ x4 → x4 ≤ Real.exp (10 : ℝ) → Real.log (Real.log x4) + x1 - x2 x4 ≤ ∑ x7 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x7, (1 : ℝ) / (↑x7 : ℝ) ∧ ∑ x7 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x7, (1 : ℝ) / (↑x7 : ℝ) ≤ Real.log (Real.log x4) + x1 + x3 x4 := by
  have h := Conjectures.Goldbach.MertensSmallRangeCert
  refine ⟨h.1, fun x4 h2 h10 => ?_⟩
  have hx := h.2 x4 h2 h10
  have hnot1 : ¬ (x4 > (10 : ℝ) ^ (12 : ℕ)) := by
    linarith [Conjectures.Cuts.Taskb7023769b47ba6306ba240bf_aux.exp_ten_le_ten_pow_twelve]
  have hlog : Real.log x4 ≤ 10 := by
    have := Real.log_le_log (by linarith : (0 : ℝ) < x4) h10
    rwa [Real.log_exp] at this
  have hnot2 : ¬ (Real.log x4 > (10 : ℝ)) := by linarith
  refine ⟨?_, ?_⟩
  · dsimp only
    have hnum : (2964e-9 : ℝ) = 2.964e-6 := by norm_num
    linarith [hx.1]
  · dsimp only
    rw [ite_eq_right hnot1, ite_eq_right hnot2]
    linarith [hx.2]
