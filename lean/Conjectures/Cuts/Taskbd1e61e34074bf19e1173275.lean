import Mathlib

namespace Conjectures.Cuts

namespace Taskbd1e61e34074bf19e1173275_aux

/-- For `t > 0`, `log t ≤ 8 * t ^ (1/8)`. -/
theorem log_le_eight_rpow {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 8 * t ^ (1 / 8 : ℝ) := by
  have h1 : Real.log (t ^ (1 / 8 : ℝ)) = (1 / 8 : ℝ) * Real.log t := Real.log_rpow ht _
  have h2 : Real.log (t ^ (1 / 8 : ℝ)) ≤ t ^ (1 / 8 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht _)
  have h3 : 0 < t ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos ht _
  linarith

/-- For `t ≥ 1`, `(log t)^2 ≤ 64 * t ^ (1/4)`. -/
theorem sq_log_le {t : ℝ} (ht : 0 < t) (ht1 : 1 ≤ t) :
    (Real.log t) ^ (2 : ℕ) ≤ 64 * t ^ (1 / 4 : ℝ) := by
  have hb := log_le_eight_rpow ht
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hsq : (Real.log t) ^ (2 : ℕ) ≤ (8 * t ^ (1 / 8 : ℝ)) ^ (2 : ℕ) :=
    pow_le_pow_left₀ hlog0 hb 2
  have hq : (t ^ (1 / 8 : ℝ)) ^ (2 : ℕ) = t ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  have hexp : (8 * t ^ (1 / 8 : ℝ)) ^ (2 : ℕ) = 64 * (t ^ (1 / 8 : ℝ)) ^ (2 : ℕ) := by ring
  linarith

end Taskbd1e61e34074bf19e1173275_aux

theorem Taskbd1e61e34074bf19e1173275 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 →
      √↑x4 * Real.log ↑x4 ^ (3 : ℕ) ≤ x1 * ↑x4 * Real.log ↑x4 := by
  intro x1 hx1
  obtain ⟨N, hN⟩ := exists_nat_ge ((64 / x1) ^ (4 : ℝ))
  refine ⟨max N 3, ?_⟩
  intro x4 hx4
  have hN4 : (N : ℝ) ≤ (x4 : ℝ) := by exact_mod_cast le_of_max_le_left hx4
  have h34 : (3 : ℝ) ≤ (x4 : ℝ) := by exact_mod_cast le_of_max_le_right hx4
  set t : ℝ := (x4 : ℝ)
  have ht : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hth : (64 / x1) ^ (4 : ℝ) ≤ t := le_trans hN hN4
  have hq4 : 64 / x1 ≤ t ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hth (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have heq : ((64 / x1) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = 64 / x1 := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have h64 : 64 ≤ x1 * t ^ (1 / 4 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hq4 hx1.le
    have hx0 : x1 ≠ 0 := ne_of_gt hx1
    field_simp at h
    linarith
  have hq : (t ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  have hmain : (Real.log t) ^ (2 : ℕ) ≤ x1 * √t := by
    have h1 := Taskbd1e61e34074bf19e1173275_aux.sq_log_le ht ht1
    have h2 : 64 * t ^ (1 / 4 : ℝ) ≤ x1 * t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) := by
      have := mul_le_mul_of_nonneg_right h64 (by positivity : (0 : ℝ) ≤ t ^ (1 / 4 : ℝ))
      linarith
    have h3 : x1 * t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) = x1 * √t := by
      rw [mul_assoc, ← pow_two, hq, ← Real.sqrt_eq_rpow]
    linarith
  have hcube : (Real.log t) ^ (3 : ℕ) ≤ x1 * √t * Real.log t := by
    have h := mul_le_mul_of_nonneg_right hmain hlog0
    linarith [show (Real.log t) ^ (2 : ℕ) * Real.log t = (Real.log t) ^ (3 : ℕ) by ring]
  have hfin : √t * (Real.log t) ^ (3 : ℕ) ≤ √t * (x1 * √t * Real.log t) :=
    mul_le_mul_of_nonneg_left hcube (Real.sqrt_nonneg t)
  have hsqrt : √t * √t = t := Real.mul_self_sqrt ht.le
  have hrhs : √t * (x1 * √t * Real.log t) = x1 * t * Real.log t := by
    calc √t * (x1 * √t * Real.log t) = x1 * (√t * √t) * Real.log t := by ring
      _ = x1 * t * Real.log t := by rw [hsqrt]
  linarith

end Conjectures.Cuts
