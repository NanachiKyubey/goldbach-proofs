import Mathlib
import Conjectures.Goldbach.DynShiftFactorMean

theorem Conjectures.Cuts.Task1543330fec93613156b0e05e : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Even x1 then ∏ x2 ∈ x1.primeFactors with (2 : ℕ) < x2, ((↑x2 : ℝ) - (1 : ℝ)) / ((↑x2 : ℝ) - (2 : ℝ)) else (0 : ℝ); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∀ (x3 : ℝ),       (2 : ℝ) ≤ x3 →         have x5 : ℝ := Real.log x3 ^ (2 : ℕ);         have x6 : ℕ := ⌊x3 / (2 : ℝ)⌋₊;         have x7 : ℕ := ⌊(x3 + (123 : ℝ) * x5) / (2 : ℝ)⌋₊;         ∑ x8 ∈ Finset.Icc (1 : ℕ) (x7 - x6), x1 x8 ^ (2 : ℕ) ≤ x2 * x5) := by
  refine ⟨262, by norm_num, ?_⟩
  intro x hx
  let lo := ⌊x / 2⌋₊
  let hi := ⌊(x + 123 * Real.log x ^ 2) / 2⌋₊
  change (∑ d ∈ Finset.Icc 1 (hi - lo),
    (if Even d then GoldbachSquareMean.Sf d else 0) ^ 2) ≤ 262 * Real.log x ^ 2
  have hlog : (1 / 2 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    linarith [Real.log_two_gt_d9]
  have hsq : (1 / 4 : ℝ) ≤ Real.log x ^ 2 := by
    nlinarith [sq_nonneg (Real.log x - 1 / 2)]
  have horder : lo ≤ hi := Nat.floor_mono (by nlinarith [sq_nonneg (Real.log x)])
  have hup : (hi : ℝ) ≤ (x + 123 * Real.log x ^ 2) / 2 :=
    Nat.floor_le (by nlinarith [sq_nonneg (Real.log x)])
  have hlow : x / 2 < (lo : ℝ) + 1 := Nat.lt_floor_add_one _
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 (hi - lo), GoldbachSquareMean.Sf d ^ 2 := by
      refine Finset.sum_le_sum fun d _ => ?_
      by_cases hd : Even d
      · simp [hd]
      · simpa [hd] using sq_nonneg (GoldbachSquareMean.Sf d)
    _ ≤ 4 * ((hi - lo : ℕ) : ℝ) := GoldbachSquareMean.Sf_sq_sum _
    _ ≤ 262 * Real.log x ^ 2 := by
      rw [Nat.cast_sub horder]
      linarith
