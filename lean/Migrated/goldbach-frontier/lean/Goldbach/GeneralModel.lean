import Goldbach.GeneralDefs
import Goldbach.ModelCount

/-! The model's two-sided approximation and the explicit singular series. -/

namespace Goldbach

open Finset
open scoped Classical

namespace GeneralTargets

lemma ramanujanInt_cast_eq {q n : ℕ} (hq : q ≠ 0) :
    (ramanujanInt q n : ℝ) = ModelCount.ram q n := by
  unfold ramanujanInt ModelCount.ram
  rw [Nat.sum_divisorsAntidiagonal' (fun j d =>
    ((ArithmeticFunction.moebius j : ℤ) : ℝ) * (if d ∣ n then (d : ℝ) else 0))]
  rw [← Nat.divisors_filter_dvd_of_dvd hq (Nat.gcd_dvd_left q n)]
  simp only [Int.cast_sum, sum_filter]
  refine sum_congr rfl fun d hd => ?_
  by_cases hdn : d ∣ n
  · have hdg : d ∣ Nat.gcd q n := Nat.dvd_gcd (Nat.mem_divisors.mp hd).1 hdn
    simp [hdg, hdn, mul_comm]
  · have hdg : ¬ d ∣ Nat.gcd q n := fun h => hdn (h.trans (Nat.gcd_dvd_right _ _))
    simp [hdg, hdn]

lemma sing_eq_singularTrunc (R n : ℕ) : ModelCount.sing R n = singularTrunc R n := by
  rw [ModelCount.sing_eq, singularTrunc]
  refine sum_congr rfl fun q hq => ?_
  rw [ramanujanInt_cast_eq (Nat.ne_of_gt (mem_Icc.mp hq).1), div_pow]
  ring

lemma addCount_filter_eq_Icc {N n : ℕ} (hn : n ≤ N) :
    (Icc 1 N).filter (fun j => j < n ∧ n - j ≤ N) = Icc 1 (n - 1) := by
  ext j
  simp only [mem_filter, mem_Icc]
  omega

/-- The two-sided model count with the interval length `n - 1` and total weight error. -/
theorem model_count_approx_sub_one {R N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    |(addCount (model R) (model R) N n).re - ((n : ℝ) - 1) * singularTrunc R n| ≤
      weightTotal R ^ 2 := by
  rw [ModelCount.addCount_model_re, addCount_filter_eq_Icc hnN, ← sing_eq_singularTrunc]
  simp only [modelR]
  rw [ModelCount.pair_expand (Icc 1 (n - 1)) (Icc 1 R) (fun j => j) (fun j => n - j)
    (modelWeight R)]
  unfold ModelCount.sing
  have h := ModelCount.quad_error (Icc 1 R) (modelWeight R)
    (fun d₁ d₂ => (((Icc 1 (n - 1)).filter (fun j => d₁ ∣ j ∧ d₂ ∣ n - j)).card : ℝ))
    (fun d₁ d₂ => ModelCount.gterm d₁ d₂ n) ((n : ℝ) - 1) 1 (by
      intro d₁ hd₁ d₂ hd₂
      have hset : (Icc 1 (n - 1)).filter (fun j => d₁ ∣ j ∧ d₂ ∣ n - j) =
          (Ioc 0 (n - 1)).filter (fun j => j ≡ 0 [MOD d₁] ∧ j ≡ n [MOD d₂]) := by
        ext j
        simp only [mem_filter, mem_Icc, mem_Ioc, Nat.modEq_zero_iff_dvd]
        by_cases hj : j ≤ n
        · rw [Nat.modEq_iff_dvd' hj]
          omega
        · omega
      rw [hset]
      simpa only [Nat.cast_sub hn1, Nat.cast_zero, Nat.cast_one, sub_zero] using
        ModelCount.card_pair_bound 0 (n - 1) d₁ d₂ n (mem_Icc.mp hd₁).1 (mem_Icc.mp hd₂).1
          (Nat.zero_le _))
  simpa only [weightTotal, one_mul] using h

private lemma singularTrunc_abs_le (R n : ℕ) : |singularTrunc R n| ≤ weightTotal R ^ 2 := by
  have h := ModelCount.quad_error (Icc 1 R) (modelWeight R) (fun _ _ => 0)
    (fun d₁ d₂ => ModelCount.gterm d₁ d₂ n) 1 1 (by
      intro d₁ hd₁ d₂ hd₂
      simpa only [one_mul, zero_sub, abs_neg, abs_of_nonneg (ModelCount.gterm_nonneg d₁ d₂ n)] using
        ModelCount.gterm_le_one d₁ d₂ n (mem_Icc.mp hd₁).1 (mem_Icc.mp hd₂).1)
  rw [← sing_eq_singularTrunc, ModelCount.sing, weightTotal]
  simpa only [mul_zero, sum_const_zero, one_mul, zero_sub, abs_neg] using h

/-- Changing the main term to `n * singularTrunc R n` costs at most another squared weight total. -/
theorem model_count_approx {R N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    |(addCount (model R) (model R) N n).re - (n : ℝ) * singularTrunc R n| ≤
      2 * weightTotal R ^ 2 := by
  calc
    _ = |((addCount (model R) (model R) N n).re - ((n : ℝ) - 1) * singularTrunc R n) +
        (-singularTrunc R n)| := by congr 1; ring
    _ ≤ |(addCount (model R) (model R) N n).re - ((n : ℝ) - 1) * singularTrunc R n| +
        |singularTrunc R n| := by
      rw [← abs_neg (singularTrunc R n)]
      exact abs_add_le _ _
    _ ≤ _ := by linarith only [model_count_approx_sub_one (R := R) hn1 hnN, singularTrunc_abs_le R n]

end GeneralTargets

/-- The truncated singular series is at least one on positive even integers. -/
theorem singularTrunc_ge_one {R n : ℕ} (hR : 2 ≤ R) (hn : Even n) (hn0 : 0 < n) :
    1 ≤ singularTrunc R n := by
  rw [← GeneralTargets.sing_eq_singularTrunc, ModelCount.sing_eq]
  exact ModelCount.singSeries_ge_one R n hR hn0 (even_iff_two_dvd.mp hn)

end Goldbach
