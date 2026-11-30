import Conjectures.Goldbach.MertensSmallRangeCert
import Mathlib.Analysis.Complex.ExponentialBounds

theorem Conjectures.Cuts.Taskbd06722fded37834be9e4bfa : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); have x2 : ℝ → ℝ := fun (x2 : ℝ) => 2964e-9 / Real.log x2; have x3 : ℝ → ℝ := fun (x3 : ℝ) => if x3 > (10 : ℝ) ^ (12 : ℕ) then 6836e-9 / Real.log x3 else if Real.log x3 > (10 : ℝ) then (2 : ℝ) / (√x3 * Real.log x3) else if Real.log x3 > 8.9 then 1614e-6 else (1 : ℝ); ∀ (x4 : ℝ), (2 : ℝ) ≤ x4 → x4 ≤ Real.exp (10 : ℝ) → Real.log (Real.log x4) + x1 - x2 x4 ≤ ∑ x7 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x7, (1 : ℝ) / ↑x7 ∧ ∑ x7 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x7, (1 : ℝ) / ↑x7 ≤ Real.log (Real.log x4) + x1 + x3 x4) := by
  dsimp only
  intro x4 hx4 hle
  have hcert := (Conjectures.Goldbach.MertensSmallRangeCert).2 x4 hx4 hle
  have hexp10 : Real.exp (10 : ℝ) ≤ (10 : ℝ) ^ (12 : ℕ) := by
    have h1 : Real.exp (10 : ℝ) = Real.exp (1 : ℝ) ^ (10 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1]
    have h2 : Real.exp (1 : ℝ) ≤ (28 : ℝ) / 10 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp (1 : ℝ) ^ (10 : ℕ) ≤ ((28 : ℝ) / 10) ^ (10 : ℕ) :=
          pow_le_pow_left₀ (Real.exp_pos 1).le h2 10
      _ ≤ (10 : ℝ) ^ (12 : ℕ) := by norm_num
  have hnot1 : ¬ (x4 > (10 : ℝ) ^ (12 : ℕ)) := not_lt.mpr (hle.trans hexp10)
  have hlog : Real.log x4 ≤ 10 := (Real.log_le_iff_le_exp (by linarith)).mpr hle
  have hnot2 : ¬ (Real.log x4 > (10 : ℝ)) := not_lt.mpr hlog
  refine ⟨?_, ?_⟩
  · simpa only [show (2964e-9 : ℝ) = (2.964e-6 : ℝ) by norm_num] using hcert.1
  · rw [if_neg hnot1, if_neg hnot2]
    simpa only [show (1614e-6 : ℝ) = (1.614e-3 : ℝ) by norm_num] using hcert.2
