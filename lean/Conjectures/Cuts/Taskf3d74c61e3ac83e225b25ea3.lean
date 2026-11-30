import Mathlib

theorem Conjectures.Cuts.Taskf3d74c61e3ac83e225b25ea3 :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℕ), (0 : ℕ) < x3 → x3 < x4 → x4 ^ (2 : ℕ) ≤ x3.primeFactors.prod id * x4.primeFactors.prod id * ((x4 - x3) / (2 : ℕ)).primeFactors.prod id * ((x4 + x3) / (2 : ℕ)).primeFactors.prod id → Real.log ↑(x4 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑(x3.primeFactors.prod id * x4.primeFactors.prod id * ((x4 - x3) / (2 : ℕ)).primeFactors.prod id * ((x4 + x3) / (2 : ℕ)).primeFactors.prod id)) := by
  intro ε hε u v hu huv hle
  set R : ℕ := u.primeFactors.prod id * v.primeFactors.prod id * ((v - u) / (2 : ℕ)).primeFactors.prod id * ((v + u) / (2 : ℕ)).primeFactors.prod id
  have hv_pos : (0 : ℕ) < v ^ (2 : ℕ) := by
    have hv : (0 : ℕ) < v := lt_trans hu huv
    positivity
  have hv_pos_r : (0 : ℝ) < ((v ^ (2 : ℕ) : ℕ) : ℝ) := Nat.cast_pos.mpr hv_pos
  have hle_r : ((v ^ (2 : ℕ) : ℕ) : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hle
  have hlog_le : Real.log ↑(v ^ (2 : ℕ)) ≤ Real.log ↑R := Real.log_le_log hv_pos_r hle_r
  have hR_ge_one : (1 : ℝ) ≤ (R : ℝ) := by
    have h1 : (1 : ℕ) ≤ R := le_trans (Nat.succ_le_of_lt hv_pos) hle
    exact_mod_cast h1
  have hlog_nonneg : (0 : ℝ) ≤ Real.log ↑R := Real.log_nonneg hR_ge_one
  nlinarith
