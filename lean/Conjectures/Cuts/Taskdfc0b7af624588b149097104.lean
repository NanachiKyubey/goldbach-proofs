import Mathlib

theorem Conjectures.Cuts.Taskdfc0b7af624588b149097104 : (∀ (x1 : ℕ), (3 : ℕ) ≤ x1 → MonotoneOn (fun (x3 : ℝ) => √x3 * (Real.log x3 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x1 * Real.log x3 / ((2 : ℝ) * Real.pi) + (3 / 8 : ℝ) * Real.log x3 + (1 / 2 : ℝ) * Real.log ↑x1)) (Set.Ici (100 : ℝ))) := by
  intro q hq x hx y _ hxy
  have hx100 : (100 : ℝ) ≤ x := hx
  have hxOne : (1 : ℝ) ≤ x := by linarith
  have hqOne : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (show 1 ≤ q from (by decide : 1 ≤ 3).trans hq)
  have hqLog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqOne
  have hxLog : 0 ≤ Real.log x := Real.log_nonneg hxOne
  have hlog : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
  have hsquare := div_le_div_of_nonneg_right (pow_le_pow_left₀ hxLog hlog 2)
    (show 0 ≤ (8 : ℝ) * Real.pi by positivity)
  have hcross := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hqLog)
    (show 0 ≤ (2 : ℝ) * Real.pi by positivity)
  have hlinear := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (3 / 8 : ℝ) by norm_num)
  exact mul_le_mul (Real.sqrt_le_sqrt hxy)
    (add_le_add (add_le_add (add_le_add hsquare hcross) hlinear) le_rfl)
    (by positivity) (Real.sqrt_nonneg y)
