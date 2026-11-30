import GBLinnikMinorFullSpectrum
import GBLinnikPrimePower
import GBLinnikMajorMoment

open Real Finset Set
noncomputable section
namespace GBLinnikMinorPrimeSpectrum
open GBLinnikCircle GBLinnikFourier GBLinnikPrimePower
open GBLinnikMGlobPointwise GBLinnikSmallPhysicalParameters
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMinorFullSpectrum

theorem third_ratio {N k : ℝ} (hk : 0 < k) (hN : 0 < N) (h : k^6 ≤ N) :
    N^(1/3:ℝ) ≤ √N/k := by
  have hm := Real.rpow_le_rpow (show 0 ≤ k^6 by positivity) h
    (show (0:ℝ)≤1/6 by norm_num)
  have he : (k^6)^(1/6:ℝ) = k := by
    rw [← Real.rpow_natCast_mul hk.le]
    norm_num
  rw [he] at hm
  have hmul := mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hN.le (1/3))
  rw [← Real.rpow_add hN,show ((1/3:ℝ)+1/6) = 1/2 by norm_num,← Real.sqrt_eq_rpow] at hmul
  exact (le_div_iff₀ hk).mpr hmul

theorem mass_sharp {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) (hmax : N≤2^143) :
    Chebyshev.psi N - Chebyshev.theta N ≤ 1.4262*√(N:ℝ) := by
  have hNp := (by norm_num : (10:ℕ)^22 ≤ (2^13-2)*2^61+4*10^18).trans hN.le
  have hnr : (10:ℝ)^22 ≤ (N:ℝ) := by exact_mod_cast hNp
  have hn : 0 < (N:ℝ) := by linarith
  have h1 : 1≤(N:ℝ) := by linarith
  have hp := (Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound (x:=(N:ℝ)) (by linarith)).2
  have hlog₄ : log 4 ≤ (1.3863:ℝ) := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have hL₀ := Real.log_nonneg h1
  have hu : 2*(N:ℝ)^(1/3:ℝ)*log N ≤ (0.039:ℝ)*√(N:ℝ) := by
    by_cases ha : N ≤ 2^100
    · have hK : (4500:ℝ)^6 ≤ (N:ℝ) := (by norm_num : (4500:ℝ)^6 ≤ 10^22).trans hnr
      have hg := third_ratio (by norm_num) hn hK
      have hb : (N:ℝ)≤(2:ℝ)^100 := by exact_mod_cast ha
      have hl := Real.log_le_log hn hb
      rw [Real.log_pow] at hl
      norm_num only [Nat.cast_ofNat] at hl
      have h70 : Real.log N ≤ (70:ℝ) := by linarith [Real.log_two_lt_d9]
      have hd := mul_le_mul hg h70 hL₀ (by positivity : 0≤√(N:ℝ)/4500)
      linarith only [hd,Real.sqrt_nonneg (N:ℝ)]
    · have hb : (N:ℝ)≤(2:ℝ)^143 := by exact_mod_cast hmax
      have hl := Real.log_le_log hn hb
      rw [Real.log_pow] at hl
      norm_num only [Nat.cast_ofNat] at hl
      have h100 : Real.log N ≤ (100:ℝ) := by linarith [Real.log_two_lt_d9]
      have ht : (2:ℝ)^100 ≤ (N:ℝ) := by exact_mod_cast (le_of_not_ge ha)
      have hK : (100000:ℝ)^6 ≤ (N:ℝ) := (by norm_num : (100000:ℝ)^6 ≤ 2^100).trans ht
      have hg := third_ratio (by norm_num) hn hK
      have hd := mul_le_mul hg h100 hL₀ (by positivity : 0≤√(N:ℝ)/100000)
      linarith only [hd,Real.sqrt_nonneg (N:ℝ)]
  exact hp.trans (by
    have h := mul_le_mul_of_nonneg_right hlog₄ (Real.sqrt_nonneg (N:ℝ))
    linarith only [h,hu,Real.sqrt_nonneg (N:ℝ)])

theorem spectrum_error {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) (hmax : N≤2^143) (θ : ℝ) :
    ‖primeSpectrum N primeLog θ-primeSpectrum N ArithmeticFunction.vonMangoldt θ‖ ≤
      1.4262*√(N:ℝ) := by
  rw [norm_sub_rev]
  let d := fun n : ℕ => ArithmeticFunction.vonMangoldt n-primeLog n
  have hd (n : ℕ) : 0 ≤ d n := sub_nonneg.mpr (primeLog_le n)
  have he : primeSpectrum N ArithmeticFunction.vonMangoldt θ-primeSpectrum N primeLog θ =
      ∑ n ∈ Finset.Ico 1 (N+1), sineCoeff N d n * wave (n:ℤ) θ := by
    unfold primeSpectrum GBLinnikCircle.spectrum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    unfold sineCoeff d
    push_cast
    ring
  rw [he]
  have h (n : ℕ) (hn : n ∈ Finset.Ico 1 (N+1)) : ‖sineCoeff N d n*wave (n:ℤ) θ‖ ≤ d n := by
    rw [norm_mul,GBLinnikMajor.wave_norm,mul_one]
    unfold sineCoeff
    rw [Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (hd n) (sq_nonneg _))]
    exact mul_le_of_le_one_right (hd n) (Real.sin_sq_le_one _)
  refine (norm_sum_le _ _).trans ((sum_le_sum h).trans ?_)
  have hm : (∑ n ∈ Finset.Ico 1 (N+1), d n) ≤ ∑ n ∈ range (N+1), d n :=
    sum_le_sum_of_subset_of_nonneg (fun n hn => mem_range.mpr (Finset.mem_Ico.mp hn).2) (fun n _ _ => hd n)
  refine hm.trans ?_
  change (∑ n ∈ range (N+1), (ArithmeticFunction.vonMangoldt n-primeLog n)) ≤ _
  rw [discrepancyMass]
  exact mass_sharp hN hmax

theorem actual_prime_minor (hGRH : rightNonvanishing) {N : ℕ}
    (hN : (2^13-2)*2^61+4*10^18<N) (hmax : N≤2^143)
    {θ Q0 D : ℝ} (hQ0 : 0<Q0) (hD : 16≤D) (hsep : 8*(D/(N:ℝ))*Q0^2<1)
    (hθ : θ∈Ioc (-(D/(N:ℝ))) (1-D/(N:ℝ)))
    (hminor : θ∉LinnikMajorIndex.major ⌊Q0⌋₊ (D/(N:ℝ))) :
    ‖primeSpectrum N primeLog θ‖ ≤
      2.081*((0.758051+largeCoef N+shoulderCoef N)*scale N) +
      (max (7*(N:ℝ)/(2*Q0)) ((N:ℝ)/(2*π*D*(D^2-1))) +
      (14*Qglob N/π)*2.081 +
      (2*Yof N)*(GBLinnikLaplaceTail.coeff (6/5)/(shiftCut N)^2)) +
      1.4262*√(N:ℝ) := by
  have h := tapered_minor hGRH hN hmax hQ0 hD hsep hθ hminor
  have he := spectrum_error hN hmax θ
  have ht : ‖primeSpectrum N primeLog θ‖ ≤
      ‖primeSpectrum N ArithmeticFunction.vonMangoldt θ‖+
      ‖primeSpectrum N primeLog θ-primeSpectrum N ArithmeticFunction.vonMangoldt θ‖ := by
    calc
      _ = ‖primeSpectrum N ArithmeticFunction.vonMangoldt θ+
            (primeSpectrum N primeLog θ-primeSpectrum N ArithmeticFunction.vonMangoldt θ)‖ := by
        rw [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  exact ht.trans (add_le_add h he)

#print axioms actual_prime_minor
end GBLinnikMinorPrimeSpectrum
