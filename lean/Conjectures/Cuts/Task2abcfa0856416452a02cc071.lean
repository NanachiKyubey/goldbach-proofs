import Mathlib
import Conjectures.Goldbach.ExplicitPsiSubTheta

theorem Conjectures.Cuts.Task2abcfa0856416452a02cc071 :
    (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → Chebyshev.psi x1 - Chebyshev.theta x1 ≤ (1 / 8000000 : ℝ) * x1 / Real.log x1) := by
  intro x hx
  have hx0 : 0 < x := (Real.exp_pos 100).trans hx
  have hx2 : 2 ≤ x := by linarith [Real.add_one_le_exp (100 : ℝ)]
  let L := Real.log x
  have hL : 100 ≤ L := by
    simpa [L] using (Real.log_lt_log (Real.exp_pos 100) hx).le
  have hL0 : 0 < L := by linarith
  have hdiff : Chebyshev.psi x - Chebyshev.theta x ≤ 3 * Real.sqrt x * L := by
    have h := (Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound hx2).2
    have hcube : x ^ (1 / 3 : ℝ) ≤ Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hlog4 : Real.log 4 ≤ L := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    change Chebyshev.psi x - Chebyshev.theta x ≤ Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * L at h
    nlinarith only [h, mul_le_mul_of_nonneg_right hlog4 (Real.sqrt_nonneg x),
      mul_le_mul_of_nonneg_right hcube hL0.le]
  have hscale : 24000000 * L ^ 2 ≤ Real.sqrt x := by
    have hk : (24000000 : ℝ) ≤ 100 ^ 10 / (2 ^ 12 * ((12).factorial : ℝ)) := by
      norm_num [Nat.factorial]
    calc
      24000000 * L ^ 2 ≤ (100 ^ 10 / (2 ^ 12 * ((12).factorial : ℝ))) * L ^ 2 :=
        mul_le_mul_of_nonneg_right hk (sq_nonneg L)
      _ ≤ (L ^ 10 / (2 ^ 12 * ((12).factorial : ℝ))) * L ^ 2 := by gcongr
      _ = (L / 2) ^ 12 / ((12).factorial : ℝ) := by ring
      _ ≤ Real.exp (L / 2) := Real.pow_div_factorial_le_exp (L / 2) (by positivity) 12
      _ = Real.sqrt x := by simp only [Real.exp_half, L, Real.exp_log hx0]
  apply (le_div_iff₀ hL0).2
  calc
    _ ≤ (3 * Real.sqrt x * L) * L := mul_le_mul_of_nonneg_right hdiff hL0.le
    _ = (1 / 8000000 : ℝ) * (Real.sqrt x * (24000000 * L ^ 2)) := by ring
    _ ≤ (1 / 8000000 : ℝ) * (Real.sqrt x * Real.sqrt x) := by gcongr
    _ = _ := by rw [Real.mul_self_sqrt hx0.le]
