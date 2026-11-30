import Mathlib
import Conjectures.Cuts.Task1a1dc8743c14ad49a610b0f7
import Conjectures.Cuts.Task871698088c7b9a82f402a542

theorem Conjectures.Cuts.Task8373509e12b9e7bc8b4c5115 :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); have x2 : ℝ → ℝ := fun (x2 : ℝ) => 2964e-9 / Real.log x2; have x3 : ℝ → ℝ := fun (x3 : ℝ) => if x3 > (10 : ℝ) ^ (12 : ℕ) then 6836e-9 / Real.log x3 else if Real.log x3 > (10 : ℝ) then (2 : ℝ) / (√x3 * Real.log x3) else if Real.log x3 > 8.9 then 1614e-6 else (1 : ℝ); ∀ (x4 : ℝ), Real.exp (10 : ℝ) < x4 → ¬Real.log x4 ≤ (3000 : ℝ) → Real.log (Real.log x4) + x1 - x2 x4 ≤ ∑ x7 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x7, (1 : ℝ) / ↑x7 ∧ ∑ x7 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x7, (1 : ℝ) / ↑x7 ≤ Real.log (Real.log x4) + x1 + x3 x4 := by
  dsimp only
  intro x hx hL
  have hxpos : 0 < x := (Real.exp_pos 10).trans hx
  have h3000 : 3000 < Real.log x := lt_of_not_ge hL
  have h100 : Real.exp 100 < x := calc
    Real.exp 100 < Real.exp (Real.log x) := Real.exp_lt_exp.mpr (by linarith)
    _ = x := Real.exp_log hxpos
  have hpow : (10 : ℝ)^12 < x := by
    by_contra! h
    have hlog := Real.log_le_log hxpos h
    rw [Real.log_pow] at hlog
    have h10 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
    norm_num at hlog
    linarith
  rw [if_pos hpow]
  exact ⟨Conjectures.Cuts.Task1a1dc8743c14ad49a610b0f7 x h100 h3000.le, Conjectures.Cuts.Task871698088c7b9a82f402a542 x h100 h3000.le⟩
