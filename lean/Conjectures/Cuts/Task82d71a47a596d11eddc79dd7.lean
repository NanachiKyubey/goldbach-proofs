import Mathlib

theorem Conjectures.Cuts.Task82d71a47a596d11eddc79dd7 : (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (100 : ℝ) < Real.log x1) := by
  intro x hx
  have h := Real.log_lt_log (Real.exp_pos 100) hx
  rwa [Real.log_exp] at h
