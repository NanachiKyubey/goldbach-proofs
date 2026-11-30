import Mathlib

namespace Conjectures.Cuts.Taskbc46ba566725330f7755fcc9_aux

lemma log_le_twelve_mul_rpow (x : ℝ) (hx : 0 < x) :
    Real.log x ≤ 12 * x ^ (1 / 12 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 12 : ℝ))
  rw [Real.log_rpow hx] at h
  linarith

end Conjectures.Cuts.Taskbc46ba566725330f7755fcc9_aux

theorem Conjectures.Cuts.Taskbc46ba566725330f7755fcc9 : ∀ (x1 : ℕ), ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x1 → (58 : ℝ) * ((2 : ℝ) * Real.log ↑x1 * (Real.log (4 : ℝ) * √↑x1 + (2 : ℝ) * ↑x1 ^ (1 / 3 : ℝ) * Real.log ↑x1)) ≤ ↑x1 / (1000 : ℝ) := by
  intro x1 hx1
  have h70 : (70 : ℕ) ^ 12 ≤ x1 := by
    have h : (70 : ℕ) ^ 12 ≤ ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) +
        (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) + 1 := by norm_num
    omega
  have hx70 : (70 : ℝ) ^ 12 ≤ (x1 : ℝ) := by
    have h : ((70 : ℕ) ^ 12 : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast h70
    simpa using h
  have hXpos : (0 : ℝ) < (x1 : ℝ) := by
    linarith [show (0 : ℝ) < (70 : ℝ) ^ 12 by positivity]
  have hX1 : (1 : ℝ) ≤ (x1 : ℝ) := by
    linarith [show (1 : ℝ) ≤ (70 : ℝ) ^ 12 by norm_num]
  set t : ℝ := (x1 : ℝ) ^ (1 / 12 : ℝ)
  have htpos : 0 < t := Real.rpow_pos_of_pos hXpos _
  have ht12 : t ^ (12 : ℕ) = (x1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    norm_num
  have ht70 : (70 : ℝ) ≤ t := by
    by_contra hlt
    have hlt' : t < 70 := lt_of_not_ge hlt
    have hp : t ^ (12 : ℕ) < (70 : ℝ) ^ 12 := pow_lt_pow_left₀ hlt' htpos.le (by norm_num)
    linarith
  have hsqrt : √(x1 : ℝ) = t ^ (6 : ℕ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    norm_num
  have hcbrt : (x1 : ℝ) ^ (1 / 3 : ℝ) = t ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    norm_num
  have hlog : Real.log (x1 : ℝ) ≤ 12 * t :=
    Conjectures.Cuts.Taskbc46ba566725330f7755fcc9_aux.log_le_twelve_mul_rpow _ hXpos
  have hlog0 : 0 ≤ Real.log (x1 : ℝ) := Real.log_nonneg hX1
  have hlog4 : Real.log (4 : ℝ) ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hinner : Real.log (4 : ℝ) * √(x1 : ℝ) + (2 : ℝ) * (x1 : ℝ) ^ (1 / 3 : ℝ) *
      Real.log (x1 : ℝ) ≤ 3 * t ^ 6 + 24 * t ^ 5 := by
    rw [hsqrt, hcbrt]
    have h1 : Real.log (4 : ℝ) * t ^ 6 ≤ 3 * t ^ 6 :=
      mul_le_mul_of_nonneg_right hlog4 (by positivity)
    have h2 : (2 : ℝ) * t ^ 4 * Real.log (x1 : ℝ) ≤ (2 : ℝ) * t ^ 4 * (12 * t) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    linarith [show (2 : ℝ) * t ^ 4 * (12 * t) = 24 * t ^ 5 by ring]
  have hstep : (2 : ℝ) * Real.log (x1 : ℝ) *
      (Real.log (4 : ℝ) * √(x1 : ℝ) + (2 : ℝ) * (x1 : ℝ) ^ (1 / 3 : ℝ) * Real.log (x1 : ℝ)) ≤
      (2 : ℝ) * (12 * t) * (3 * t ^ 6 + 24 * t ^ 5) := by
    have hA : (2 : ℝ) * Real.log (x1 : ℝ) ≤ (2 : ℝ) * (12 * t) :=
      mul_le_mul_of_nonneg_left hlog (by norm_num)
    exact mul_le_mul hA hinner (by positivity) (by positivity)
  have hpoly : (58 : ℝ) * ((2 : ℝ) * (12 * t) * (3 * t ^ 6 + 24 * t ^ 5)) ≤ t ^ 12 / 1000 := by
    have h70p5 : (70 : ℝ) ^ 5 = 1680700000 := by norm_num
    have h5 : (70 : ℝ) ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ (by norm_num) ht70 5
    have h6 : (70 : ℝ) ^ 5 * t ≤ t ^ 5 * t := mul_le_mul_of_nonneg_right h5 htpos.le
    have hkey : 4176000 * t + 33408000 ≤ t ^ 6 := by
      have h : t ^ 5 * t = t ^ 6 := by ring
      linarith
    have hfin : 4176000 * t ^ 7 + 33408000 * t ^ 6 ≤ t ^ 12 := by
      calc 4176000 * t ^ 7 + 33408000 * t ^ 6 = (4176000 * t + 33408000) * t ^ 6 := by ring
        _ ≤ t ^ 6 * t ^ 6 := mul_le_mul_of_nonneg_right hkey (by positivity)
        _ = t ^ 12 := by ring
    have hexp : (58 : ℝ) * ((2 : ℝ) * (12 * t) * (3 * t ^ 6 + 24 * t ^ 5)) =
        4176 * t ^ 7 + 33408 * t ^ 6 := by ring
    linarith
  linarith [ht12]
