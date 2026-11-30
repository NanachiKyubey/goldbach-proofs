import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- child 1 en: On the band from log x above 100 to 10000, certify the relative theta error at most one ten-billionth, as supplied by the BKLNW table at 100.
-- child 1 zh: 在 100 < log x ≤ 10000 的区间，证明相对误差至多为百亿分之一，可由 BKLNW 在 100 处的表界给出。
-- child 2 en: On log x at least 10000, establish the Johnston and Yang theta estimate with parameters 9.40, 1.515 and 0.8274.
-- child 2 zh: 在 log x ≥ 10000 的无界尾段，建立参数为 9.40、1.515 和 0.8274 的 Johnston–Yang 指数衰减界。

theorem Conjectures.Cuts.Cut0622f5c555f7a7d7aa32d070
    (band : ∀ x : ℝ, Real.exp 100 < x → Real.log x ≤ 10000 →
      |Chebyshev.theta x - x| ≤ x / 10000000000)
    (tail : ∀ x : ℝ, 10000 ≤ Real.log x →
      |Chebyshev.theta x - x| ≤ 9.40 * x * Real.rpow (Real.log x) (1.515 : ℝ) *
        Real.exp (-0.8274 * Real.rpow (Real.log x) (1/2 : ℝ))) :
    (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → |Chebyshev.theta x1 - x1| ≤ (1 / 1000000 : ℝ) * x1 / Real.log x1) := by
  intro x hx
  let t := Real.log x
  have hxpos : 0 < x := (Real.exp_pos _).trans hx
  have ht : 100 < t := (Real.lt_log_iff_exp_lt hxpos).mpr hx
  have htpos : 0 < t := by linarith
  change _ ≤ (1/1000000 : ℝ)*x/t
  by_cases hband : t ≤ 10000
  · apply (band x hx hband).trans
    apply (le_div_iff₀ htpos).mpr
    calc
      _ ≤ (x/10000000000)*10000 := mul_le_mul_of_nonneg_left hband (by positivity)
      _ = _ := by ring
  · have htlarge : 10000 ≤ t := le_of_not_ge hband
    let s := Real.sqrt t
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hsq : s^2 = t := Real.sq_sqrt htpos.le
    have hs100 : (100:ℝ) ≤ s := by nlinarith
    have hpower : (100:ℝ)^14 ≤ s^14 := by gcongr
    have hcoef : (10000000:ℝ) * (Nat.factorial 20 : ℝ) ≤ (4/5:ℝ)^20*s^14 := by
      calc
        _ ≤ (4/5:ℝ)^20 * 100^14 := by norm_num [Nat.factorial]
        _ ≤ _ := mul_le_mul_of_nonneg_left hpower (by positivity)
    have hexp : 10000000*t^3 ≤ Real.exp (4/5*s) := by
      apply le_trans _ (Real.pow_div_factorial_le_exp (4/5*s) (show 0 ≤ 4/5*s by positivity) 20)
      apply (le_div_iff₀ (by positivity)).mpr
      calc
        _ = (10000000 * (Nat.factorial 20 : ℝ))*s^6 := by rw [← hsq]; ring
        _ ≤ ((4/5:ℝ)^20*s^14)*s^6 := mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = _ := by ring
    have hp : t ^ (1.515:ℝ) ≤ t^2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ t by linarith)
        (show (1.515:ℝ) ≤ 2 by norm_num)
    have he : Real.exp (-0.8274*s) ≤ Real.exp (-(4/5*s)) := by
      apply Real.exp_le_exp.mpr
      linarith only [hs]
    have hbound := tail x htlarge
    change _ ≤ 9.40*x*t^(1.515:ℝ)*Real.exp (-0.8274*t^(1/2:ℝ)) at hbound
    rw [← Real.sqrt_eq_rpow] at hbound
    apply hbound.trans
    calc
      _ ≤ (10*x*t^2)*Real.exp (-(4/5*s)) := by gcongr <;> norm_num
      _ = (10*x*t^2)/Real.exp (4/5*s) := by simp only [Real.exp_neg,div_eq_mul_inv]
      _ ≤ _ := by
        apply (div_le_div_iff₀ (Real.exp_pos _) htpos).mpr
        calc
          _ = (1/1000000*x)*(10000000*t^3) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
