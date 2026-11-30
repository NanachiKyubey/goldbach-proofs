import Mathlib

theorem Conjectures.Cuts.Taskca0c9b497fb8eaec1cd690b9 :
    (∀ (x1 : ℕ), Nat.Prime x1 → (7 : ℕ) ≤ x1 → ∃ (x4 : ℝ), ∀ (x5 x6 : ℕ), (0 : ℕ) < x5 → (0 : ℕ) < x6 → x5.Coprime x6 → x5 + x6 ≤ (x5 * x6 * (x5 + x6)).primeFactors.prod id → Real.log ((16 : ℝ) * (↑x5 ^ (2 : ℕ) + ↑x5 * ↑x6 + ↑x6 ^ (2 : ℕ))) / (2 : ℝ) ≤ ((1 : ℝ) + (4 : ℝ) * ↑x1 / ((↑x1 - (3 : ℝ)) * (↑x1 + (1 : ℝ)))) * Real.log ↑((x5 * x6 * (x5 + x6)).primeFactors.prod id) + x4) := by
  intro l _hl h7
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
  have hsum_le : (a : ℝ) + (b : ℝ) ≤ (((a * b * (a + b)).primeFactors.prod id : ℕ) : ℝ) := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr hle
  have hlog_rad : Real.log ((a : ℝ) + (b : ℝ)) ≤ Real.log (((a * b * (a + b)).primeFactors.prod id : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) hsum_le
  have hrad_ge1 : (1 : ℝ) ≤ (((a * b * (a + b)).primeFactors.prod id : ℕ) : ℝ) := by
    have hab1 : (1 : ℝ) ≤ (a : ℝ) + (b : ℝ) := by
      rw [← Nat.cast_add]
      exact Nat.cast_le.mpr (by omega : 1 ≤ a + b)
    linarith
  have hrad_log_nonneg : 0 ≤ Real.log (((a * b * (a + b)).primeFactors.prod id : ℕ) : ℝ) :=
    Real.log_nonneg hrad_ge1
  have hl7 : (7 : ℝ) ≤ (l : ℝ) := by exact_mod_cast h7
  have hcoeff_nonneg : 0 ≤ (4 : ℝ) * (l : ℝ) / (((l : ℝ) - 3) * ((l : ℝ) + 1)) :=
    div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have hextra : 0 ≤ ((4 : ℝ) * (l : ℝ) / (((l : ℝ) - 3) * ((l : ℝ) + 1))) *
      Real.log (((a * b * (a + b)).primeFactors.prod id : ℕ) : ℝ) :=
    mul_nonneg hcoeff_nonneg hrad_log_nonneg
  linarith
