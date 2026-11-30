import Mathlib

theorem Conjectures.Cuts.Taskc0f2a54726554965f17c5aa6 :
    (∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2.Coprime x3 → (x2 + x3) ^ (8 : ℕ) ≤ (x2 * x3 * (x2 + x3)).primeFactors.prod id ^ (15 : ℕ) → Real.log ((16 : ℝ) * (↑x2 ^ (2 : ℕ) + ↑x2 * ↑x3 + ↑x3 ^ (2 : ℕ))) / (2 : ℝ) ≤ (15 / 8 : ℝ) * Real.log ↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) + x1) := by
  refine ⟨Real.log 4, fun a b ha hb _hcop hle => ?_⟩
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hpoly : 16 * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) ≤ (4 * ((a : ℝ) + (b : ℝ))) ^ 2 := by
    nlinarith
  have hlog1 : Real.log (16 * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2)) ≤
      Real.log ((4 * ((a : ℝ) + (b : ℝ))) ^ 2) :=
    Real.log_le_log (by positivity) hpoly
  have hlog2 : Real.log ((4 * ((a : ℝ) + (b : ℝ))) ^ 2) = 2 * (Real.log 4 + Real.log ((a : ℝ) + (b : ℝ))) := by
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)]
    norm_num
  have hcast : (((a : ℝ) + (b : ℝ))) ^ (8 : ℕ) ≤ (((a * b * (a + b)).primeFactors.prod id : ℕ) : ℝ) ^ (15 : ℕ) := by
    rw [← Nat.cast_add, ← Nat.cast_pow, ← Nat.cast_pow]
    exact Nat.cast_le.mpr hle
  have hlog_rad := Real.log_le_log (pow_pos (by positivity) 8) hcast
  rw [Real.log_pow, Real.log_pow] at hlog_rad
  have h8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
  have h15 : ((15 : ℕ) : ℝ) = 15 := by norm_num
  rw [h8, h15] at hlog_rad
  linarith
