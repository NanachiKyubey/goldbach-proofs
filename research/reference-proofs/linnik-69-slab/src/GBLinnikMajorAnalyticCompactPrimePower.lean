import GBLinnikMajorAnalyticCompactDiscrete
import Mathlib.NumberTheory.Chebyshev

open Finset ArithmeticFunction
open scoped ArithmeticFunction
namespace GBLinnikMajorAnalyticCompactPrimePower

/-- Include also 2 itself: all residual even terms, and all higher prime
powers, fit inside the same logarithmic Parseval coefficient. -/
def support (N : ℕ) : Finset ℕ := ((range (N+1)).filter fun n => ¬(n.Prime ∧ n≠2)).filter IsPrimePow

theorem coefficient_energy {N : ℕ} (hN : 4≤N) :
    (∑ n ∈ support N, (Λ n)^2) ≤ Real.log 4 * Real.log (N:ℝ)*√(N:ℝ) := by
  classical
  let s := support N
  have hN0 : 0<N := by omega
  have hNr0 : 0<(N:ℝ) := by exact_mod_cast hN0
  have hLog := Real.log_nonneg (show (1:ℝ)≤N by exact_mod_cast hN0)
  have hinfo {n : ℕ} (hn : n ∈ s) : n≤N ∧ ¬(n.Prime ∧ n≠2) ∧ IsPrimePow n := by
    unfold s support at hn
    obtain ⟨h2,h3⟩ := mem_filter.mp hn
    exact ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h2).1),(mem_filter.mp h2).2,h3⟩
  have hmaps : ∀ n ∈ s, n.minFac ∈ Nat.primesLE ⌊√(N:ℝ)⌋₊ := by
    intro n hn
    obtain ⟨hnN,hn',hpow⟩ := hinfo hn
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hpow
    rw [hp.pow_minFac hk.ne', Nat.mem_primesLE]
    refine ⟨?_,hp⟩
    apply (Nat.le_floor_iff (Real.sqrt_nonneg _)).2
    apply (Real.le_sqrt (by positivity) hNr0.le).2
    have hp2 : p^2≤N := by
      by_cases h : 2≤k
      · exact (Nat.pow_le_pow_right hp.pos h).trans hnN
      have hk' : k=1 := by omega
      subst k
      simp only [pow_one] at hn' hnN
      have hh : p=2 := by by_contra he; exact hn' ⟨hp,he⟩
      simpa [hh] using hN
    exact_mod_cast hp2
  have hfiber (p : ℕ) (hp' : p ∈ Nat.primesLE ⌊√(N:ℝ)⌋₊) :
      (∑ n ∈ s.filter (fun n => n.minFac=p), (Λ n)^2) ≤ Real.log (N:ℝ)*Real.log (p:ℝ) := by
    have hp : p.Prime := (Nat.mem_primesLE.mp hp').2
    have hLogp : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    have hsub : s.filter (fun n => n.minFac=p) ⊆ (p ^ Nat.log p N).divisors := by
      intro n hn
      obtain ⟨hn', hmin⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnN, _, hpow⟩ := hinfo hn'
      obtain ⟨k, _, _, heq⟩ := (isPrimePow_nat_iff_bounded_log_minFac n).mp hpow
      rw [hmin] at heq
      have hk : k ≤ Nat.log p N := (Nat.le_log_iff_pow_le hp.one_lt hN0.ne').2
        (heq ▸ hnN)
      apply Nat.mem_divisors.mpr
      refine ⟨?_, pow_ne_zero _ hp.ne_zero⟩
      rw [heq]
      exact pow_dvd_pow p hk
    calc
      _ = (∑ n ∈ s.filter (fun n => n.minFac=p), Λ n)*Real.log (p:ℝ) := by
        rw [Finset.sum_mul]
        apply sum_congr rfl
        intro n hn
        obtain ⟨hn', hmin⟩ := Finset.mem_filter.mp hn
        have he : Λ n = Real.log (p:ℝ) := by
          rw [ArithmeticFunction.vonMangoldt_apply,if_pos (hinfo hn').2.2,hmin]
        rw [he,pow_two]
      _ ≤ (∑ n ∈ (p ^ Nat.log p N).divisors, Λ n)*Real.log (p:ℝ) :=
        mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)) hLogp
      _ = Real.log ((p ^ Nat.log p N : ℕ):ℝ)*Real.log (p:ℝ) := by rw [vonMangoldt_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast pow_pos hp.pos (Nat.log p N))
          (by exact_mod_cast Nat.pow_log_le_self p hN0.ne')) hLogp
  calc
    _ = ∑ p ∈ Nat.primesLE ⌊√(N:ℝ)⌋₊, ∑ n ∈ s.filter (fun n => n.minFac=p), (Λ n)^2 :=
      (Finset.sum_fiberwise_of_maps_to hmaps (fun n => (Λ n)^2)).symm
    _ ≤ ∑ p ∈ Nat.primesLE ⌊√(N:ℝ)⌋₊, Real.log (N:ℝ)*Real.log (p:ℝ) := sum_le_sum hfiber
    _ = Real.log (N:ℝ)*Chebyshev.theta √(N:ℝ) := by rw [← mul_sum, Chebyshev.theta_eq_sum_primesLE]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg (N:ℝ))) hLog
      linarith


open GBLinnikFourier MeasureTheory Complex
open scoped ComplexConjugate

lemma wave_norm (n : ℤ) (β : ℝ) : ‖wave n β‖=1 := by
  unfold wave
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

lemma wave_conj (n : ℤ) (β : ℝ) : conj (wave n β)=wave (-n) β := by
  rw [← Complex.inv_eq_conj (wave_norm n β)]
  have h0 : wave n β≠0 := by unfold wave; exact Complex.exp_ne_zero _
  have h1 : wave n β*wave (-n) β=1 := by
    rw [← wave_add,add_neg_cancel]
    simp [wave]
  calc
    _ = (wave n β)⁻¹*(wave n β*wave (-n) β) := by rw [h1,mul_one]
    _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ h0,one_mul]

theorem circle_parseval (s : Finset ℕ) (a : ℕ→ℂ) :
    (∫ β in (0:ℝ)..1, ‖∑ n ∈ s, a n*wave (n:ℤ) β‖^2) = ∑ n ∈ s, ‖a n‖^2 := by
  classical
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, wave_conj]
  have h (n m : ℕ) (β : ℝ) :
      a n*wave (n:ℤ) β*(conj (a m)*wave (-(m:ℤ)) β) =
      a n*conj (a m)*wave ((n:ℤ)-(m:ℤ)) β := by
    rw [sub_eq_add_neg,wave_add]
    ring
  simp_rw [h]
  have hW (n : ℤ) : Continuous (wave n) := by unfold wave; fun_prop
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro n hn
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, wave_orthogonal]
      rw [sum_eq_single n]
      · simp
      · intro m hm hmn
        have hnm : (n:ℤ)-(m:ℤ)≠0 := by exact sub_ne_zero.mpr (by exact_mod_cast hmn.symm)
        simp [hnm]
      · simp [hn]
    · exact fun m _ => (continuous_const.mul (hW _)).intervalIntegrable _ _
  · intro n _
    exact (continuous_finsetSum _ (fun m _ => continuous_const.mul (hW _))).intervalIntegrable _ _

noncomputable def primeError (N : ℕ) (β : ℝ) : ℂ :=
    ∑ n ∈ support N,
      (((Real.sin (Real.pi*(n:ℝ)/N)^2:ℝ):ℂ)*(Λ n:ℂ))*wave (n:ℤ) β

theorem prime_error_energy {N : ℕ} (hN : 4≤N) :
    (∫ β in (0:ℝ)..1, ‖primeError N β‖^2) ≤ 1.4262 * Real.log (N:ℝ)*√(N:ℝ) := by
  unfold primeError
  rw [circle_parseval]
  have h : ∀ (n : ℕ), ‖((Real.sin (Real.pi*(n:ℝ)/N)^2:ℝ):ℂ)*(Λ n:ℂ)‖^2 ≤ (Λ n)^2 := by
    intro n
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _),abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact pow_le_pow_left₀ (by positivity [ArithmeticFunction.vonMangoldt_nonneg (n:=n)])
      (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (Real.sin_sq_le_one _)) 2
  have hS := (sum_le_sum (fun n _ => h n)).trans (coefficient_energy hN)
  refine hS.trans ?_
  have hLog : Real.log 4≤(1.4262:ℝ) := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have hN' : (1:ℝ)≤N := by
    have h : 1≤N := by omega
    exact_mod_cast h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLog (Real.log_nonneg hN')) (Real.sqrt_nonneg _)


open GBLinnikMajorAnalyticCompactGauss
open GBLinnikMajorAnalyticCompactDiscrete (moebiusRatio)
noncomputable def oddPrime (N : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ range (N+1), if n.Prime ∧ n≠2 then sineCoeff N n*wave (n:ℤ) β else 0

theorem vonMangoldt_oddPrime_eq (N : ℕ) (β : ℝ) :
    compactPrime N β = oddPrime N β+primeError N β := by
  classical
  unfold compactPrime oddPrime primeError support
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  have hs : (Ico 1 (N+1) : Finset ℕ)⊆range (N+1) := fun n hn => mem_range.mpr (mem_Ico.mp hn).2
  have hSum : (∑ n ∈ Ico 1 (N+1), sineCoeff N n*wave (n:ℤ) β) =
      ∑ n ∈ range (N+1), sineCoeff N n*wave (n:ℤ) β := by
    apply sum_subset hs
    intro n hn hb
    have hz : n=0 := by
      have := mem_range.mp hn
      simp only [mem_Ico,not_and_or] at hb
      omega
    simp [hz,sineCoeff]
  rw [hSum]
  apply sum_congr rfl
  intro n _
  unfold sineCoeff
  by_cases h : n.Prime ∧ n≠2
  · simp only [if_pos h,if_neg (not_not_intro h),ite_self,add_zero]
  · simp only [if_neg h,if_pos h,zero_add]
    by_cases hp : IsPrimePow n
    · rw [if_pos hp]
    · rw [if_neg hp,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]
      simp

lemma wave_half_odd {n : ℕ} (hn : Odd n) : wave (n:ℤ) (1/2) = -1 := by
  obtain ⟨k,hk⟩ := hn
  unfold wave
  have he : ((2:ℂ)*↑Real.pi*Complex.I*↑(n:ℤ)*↑(1/2:ℝ)) =
      (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)+((Real.pi:ℂ)*Complex.I) := by
    push_cast
    norm_num
    rw [show (n:ℂ)=2*(k:ℂ)+1 by exact_mod_cast (show n=2*k+1 by omega)]
    ring
  rw [he,Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,one_mul,Complex.exp_pi_mul_I]

theorem oddPrime_half (N : ℕ) (β : ℝ) :
    oddPrime N (β+1/2) = -oddPrime N β := by
  classical
  unfold oddPrime
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro n _
  by_cases hp : n.Prime ∧ n≠2
  · rw [if_pos hp,if_pos hp,wave_add_arg,wave_half_odd (hp.1.odd_of_ne_two hp.2)]
    ring
  · rw [if_neg hp,if_neg hp,neg_zero]

theorem moebiusRatio_double {q : ℕ} (hq : Odd q) :
    moebiusRatio (2*q) = -moebiusRatio q := by
  have hc : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq
  unfold moebiusRatio
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
    Nat.totient_mul hc,ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  push_cast
  norm_num [neg_div]

end GBLinnikMajorAnalyticCompactPrimePower
#print axioms GBLinnikMajorAnalyticCompactPrimePower.coefficient_energy

#print axioms GBLinnikMajorAnalyticCompactPrimePower.prime_error_energy

#print axioms GBLinnikMajorAnalyticCompactPrimePower.vonMangoldt_oddPrime_eq
#print axioms GBLinnikMajorAnalyticCompactPrimePower.oddPrime_half
