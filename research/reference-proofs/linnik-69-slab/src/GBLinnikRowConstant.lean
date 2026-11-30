import GBLinnikDigammaUpper
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace GBLinnikRowConstant

/-- The elementary digamma bound at 5/4 or 7/4, combined with the right
Euler-series bound for L'/L, fits the manuscript's row offset 1. -/
theorem row_offset {q x t ψ E : ℝ} (hq : 0 < q) (hx : 0 ≤ x) (hx' : x ≤ 7/4)
    (hψ : ψ ≤ Real.log (x^2+(t/2)^2)/2+1)
    (hE : E ≤ 3/4) (hN : 0 < x^2+(t/2)^2) :
    Real.log q - Real.log Real.pi + ψ + 2*E ≤ Real.log (q*(|t|+4)) + 1 := by
  let M := (|t|+4)/2
  have hM : 0 < M := by dsimp [M]; positivity
  have h1 : x+|t|/2 ≤ M := by dsimp [M]; linarith
  have h2 : 0 ≤ x+|t|/2 := by positivity
  have h3 := pow_le_pow_left₀ h2 h1 2
  have hz : x^2+(t/2)^2 ≤ M^2 := by
    have ht : 0 ≤ x*|t| := mul_nonneg hx (abs_nonneg _)
    have he : |t|^2 = t^2 := sq_abs _
    nlinarith only [h3,ht,he]
  have hlog := Real.log_le_log hN hz
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hlo : (1.5:ℝ) ≤ Real.log Real.pi + Real.log 2 := by
    have he : Real.exp (1.5:ℝ) ^ 2 < (6:ℝ)^2 := by
      rw [← Real.exp_nat_mul]
      have hEq : (2:ℕ)*(1.5:ℝ) = (3:ℕ)*(1:ℝ) := by norm_num
      rw [hEq,Real.exp_nat_mul]
      exact (pow_lt_pow_left₀ ((show Real.exp 1 < 3 by linarith [Real.exp_one_lt_d9]))
        (Real.exp_nonneg _) (by decide : 3 ≠ 0)).trans (by norm_num)
    have hd : Real.exp (1.5:ℝ) < 6 := by
      by_contra! hn
      exact (not_le_of_gt he) (pow_le_pow_left₀ (by norm_num) hn 2)
    have h2 : Real.exp (1.5:ℝ) ≤ Real.pi * 2 := by linarith [Real.pi_gt_three]
    have hh := (Real.le_log_iff_exp_le (by positivity : 0<Real.pi*2)).2 h2
    rwa [Real.log_mul Real.pi_ne_zero (by norm_num)] at hh
  rw [Real.log_mul hq.ne' (by positivity)]
  have hMlog : Real.log M = Real.log (|t|+4) - Real.log 2 := by
    dsimp [M]
    rw [Real.log_div (by positivity) (by norm_num)]
  rw [hMlog] at hlog
  linarith only [hψ,hE,hlo,hlog]

end GBLinnikRowConstant
