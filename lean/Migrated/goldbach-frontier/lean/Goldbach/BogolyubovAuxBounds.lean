import Mathlib

/-! Numerical estimates for the rank and radius of the cyclic Bohr neighbourhood. -/

namespace Goldbach.Bogolyubov

/-- With `k=t+5` smoothing steps and logarithmic reciprocal density at most
`1+t(128(k+1))²(t+2)`, Chang's rank bound and the radius used in Fourier smoothing
satisfy the polynomial estimate in the transfer theorem. -/
theorem bohr_parameters {n u r t : ℕ} (hu : 0 < u) (hn : 0 < n)
    (hsize : n ≤ 2 ^ (1 + t * ((128 * (t + 5 + 1)) ^ 2 * (t + 2))) * u)
    (hr : (r : ℝ) ≤ 128 * Real.log ((n : ℝ) / u)) :
    (r + 1 : ℝ) * (1 + Real.log (8 * (↑(16 * 2 ^ t * (r + 1) : ℕ) : ℝ))) ≤
      (2 : ℝ) ^ 38 * (t + 1 : ℝ) ^ (5 : ℕ) := by
  let q := 1 + t * ((128 * (t + 5 + 1)) ^ 2 * (t + 2))
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hdiv : (n : ℝ) / u ≤ (2 : ℝ) ^ q := (div_le_iff₀ hu').2 (by exact_mod_cast hsize)
  have hlog := Real.log_le_log (by positivity : 0 < (n : ℝ) / u) hdiv
  rw [Real.log_pow] at hlog
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hq : Real.log ((n : ℝ) / u) ≤ q := hlog.trans (by
    simpa using mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) q))
  let B : ℝ := 2 ^ 30 * (t + 1 : ℝ) ^ (4 : ℕ)
  have hB : (r : ℝ) + 1 ≤ B := by
    refine (show (r : ℝ) + 1 ≤ 128 * (q : ℝ) + 1 by linarith).trans ?_
    dsimp [q, B]
    push_cast
    ring_nf
    nlinarith [Nat.cast_nonneg (α := ℝ) t, sq_nonneg (t : ℝ),
      pow_nonneg (Nat.cast_nonneg (α := ℝ) t) 3, pow_nonneg (Nat.cast_nonneg (α := ℝ) t) 4]
  have hlogr : Real.log ((r : ℝ) + 1) ≤ 30 + 4 * t := by
    have h := Real.log_le_log (by positivity) hB
    dsimp [B] at h
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
    have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < (t : ℝ) + 1)
    push_cast at h
    linarith
  have hK : 1 + Real.log (8 * (↑(16 * 2 ^ t * (r + 1) : ℕ) : ℝ)) ≤
      256 * ((t : ℝ) + 1) := by
    push_cast
    rw [show 8 * (16 * (2 : ℝ)^t * (↑r+1)) = 128 * 2^t * (↑r+1) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) t)
    linarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 128), Nat.cast_nonneg (α := ℝ) t]
  calc
    _ ≤ ((r : ℝ) + 1) * (256 * ((t : ℝ) + 1)) := mul_le_mul_of_nonneg_left hK (by positivity)
    _ ≤ B * (256 * ((t : ℝ) + 1)) := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = _ := by dsimp [B]; ring

end Goldbach.Bogolyubov
