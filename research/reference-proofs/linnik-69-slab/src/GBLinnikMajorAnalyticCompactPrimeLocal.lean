import GBLinnikMajorAnalyticCompactOddError

open Finset ArithmeticFunction
open scoped ArithmeticFunction
namespace GBLinnikMajorAnalyticCompactPrimeLocal
noncomputable section
open GBLinnikMajorAnalyticCompactPrimePower
open GBLinnikMajorAnalyticCompactOddError
open GBLinnikFourier

theorem pointwise_odd_pp {N : ℕ} (hN : 4≤N) (β : ℝ) :
    ‖oddPrimeError N β‖ ≤ 3*Real.log (N:ℝ)*√(N:ℝ) := by
  classical
  unfold oddPrimeError
  have ht (n : ℕ) (hn : n∈(support N).filter Odd) :
      ‖((Real.sin (Real.pi*(n:ℝ)/N)^2:ℝ):ℂ)*(Λ n:ℂ)*wave (n:ℤ) β‖≤2*(Λ n)^2 := by
    have hp : IsPrimePow n := (mem_filter.mp (mem_filter.mp hn).1).2
    have hmin : n.minFac.Prime := by
      obtain ⟨p,k,hp',hk,rfl⟩ := (isPrimePow_nat_iff n).mp hp
      rwa [hp'.pow_minFac hk.ne']
    have hΛ : 1/2≤Λ n := by
      rw [vonMangoldt_apply,if_pos hp]
      have hh := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤n.minFac by exact_mod_cast hmin.two_le)
      linarith [Real.log_two_gt_d9]
    have hh : 0≤Λ n := vonMangoldt_nonneg
    rw [norm_mul,norm_mul,wave_norm,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.sin _)),abs_of_nonneg hh]
    apply (mul_le_of_le_one_left hh (Real.sin_sq_le_one _)).trans
    nlinarith only [mul_nonneg hh (show 0≤2*Λ n-1 by linarith)]
  have hs := (norm_sum_le _ _).trans (sum_le_sum ht)
  rw [← mul_sum] at hs
  have hZ : (∑ n ∈ (support N).filter Odd, (Λ n)^2)≤Real.log 4*Real.log (N:ℝ)*√(N:ℝ) := by
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset Odd _) (fun _ _ _ => sq_nonneg _)).trans (coefficient_energy hN)
  have hLg : 2*Real.log 4≤3 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  apply hs.trans
  apply (mul_le_mul_of_nonneg_left hZ (show (0:ℝ)≤2 by norm_num)).trans
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLg (Real.log_nonneg hN1)) (Real.sqrt_nonneg (N:ℝ))
  convert he using 1 <;> ring

end
end GBLinnikMajorAnalyticCompactPrimeLocal
#print axioms GBLinnikMajorAnalyticCompactPrimeLocal.pointwise_odd_pp
