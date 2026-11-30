import GBLinnikEnergySingularLink
import GBLinnikSelbergMainMassUpper

open Finset Real
noncomputable section
namespace GBLinnikEnergySingularBounds
open GBLinnikEnergySingularLink GBLinnikEnergyPairCaps GBLinnikFejerLag
open GBLinnikWeightedCorrelation GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikSelbergWeighted

theorem fullShift_factor_le (s : ℕ) (hs : 0<s) :
    fullShiftEuler (2^s-1) ≤
      (∏ p∈smallPrimes 2048 (2^s-1), (1+1/((p:ℝ)-2))) *
        (1+1/(2047:ℝ))^(s/11) := by
  let h : ℕ := 2^s-1
  let f := fun p : ℕ => (1+1/((p:ℝ)-2))
  have h0 : 0<h := mersenne_pos hs
  have hO : Odd h := mersenne_odd hs
  have hf (p : ℕ) (hp : p∈h.primeFactors) : 0≤f p := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hnd : p≠2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hO) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
    have hR : (2:ℝ)<p := by exact_mod_cast (show 2<p by have := hpr.two_le; omega)
    unfold f
    positivity
  have hh : h.primeFactors.filter Odd = h.primeFactors := by
    apply filter_eq_self.2
    intro p hp
    apply Nat.not_even_iff_odd.mp
    intro he
    exact (Nat.not_even_iff_odd.mpr hO)
      (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans (Nat.dvd_of_mem_primeFactors hp)))
  have hP : (2:ℕ)^s < 2048^(s/11+1) := by
    rw [show (2048:ℕ)=2^11 by norm_num,←pow_mul]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hLC : (largePrimes 2048 h).card≤s/11 :=
    large_prime_count h0 (Nat.sub_le _ _) (by norm_num) hP
  have hLP : (∏ p∈largePrimes 2048 h, f p) ≤ (1+1/(2047:ℝ))^(s/11) := by
    calc
      _ ≤ ∏ _p∈largePrimes 2048 h, (1+1/(2047:ℝ)) := by
        apply Finset.prod_le_prod₀ (fun p hp => hf p (mem_filter.mp hp).1)
        intro p hp
        have hp' : 2048<p := (mem_filter.mp hp).2
        have hP' : (2049:ℝ)≤p := by exact_mod_cast (show 2049≤p by omega)
        unfold f
        exact add_le_add_right (one_div_le_one_div_of_le (by norm_num) (by linarith)) _
      _ = (1+1/(2047:ℝ))^(largePrimes 2048 h).card := by simp
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hLC
  change fullShiftEuler h≤ (∏ p∈smallPrimes 2048 h,f p)*(1+1/(2047:ℝ))^(s/11)
  unfold fullShiftEuler
  rw [hh]
  change (∏ p∈h.primeFactors,f p)≤_
  have hsplit : (∏p∈smallPrimes 2048 h,f p)*(∏p∈largePrimes 2048 h,f p)=
      ∏p∈h.primeFactors,f p := by
    simpa only [smallPrimes,largePrimes,not_le] using
      (prod_filter_mul_prod_filter_not h.primeFactors (fun p => p≤2048) f)
  rw [←hsplit]
  exact mul_le_mul_of_nonneg_left hLP (prod_nonneg (fun p hp=>hf p (mem_filter.mp hp).1))

theorem lag_series_le (s : ℕ) (hs : 0<s) (hC : twinPrimeConstant≤1321/2000) :
    oddRamSeries (2^s-1) ≤ (1321/2000:ℝ) *
      (∏ p∈smallPrimes 2048 (2^s-1), (1+1/((p:ℝ)-2))) * (1+1/(2047:ℝ))^(s/11) := by
  rw [oddRamSeries_shift_factor (mersenne_pos hs),mul_assoc]
  apply mul_le_mul hC (fullShift_factor_le s hs)
  · unfold fullShiftEuler
    exact prod_nonneg fun p hp => by
      have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
      have hPo := (mem_filter.mp hp).2
      have ht : (2:ℝ)<p := by
        exact_mod_cast (show 2<p by have := hpr.two_le; rcases hPo with ⟨a,ha⟩; omega)
      positivity
  · norm_num

theorem shiftEuler_pos (z h : ℕ) : 0<shiftEuler z h := by
  unfold shiftEuler
  apply Finset.prod_pos
  intro p hp
  have hP := Nat.prime_of_mem_primeFactors hp
  have hd : p∣cutoffProduct z := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left _ _)
  have hnz : cutoffProduct z≠0 := by
    unfold cutoffProduct
    exact Finset.prod_ne_zero_iff.mpr (fun q hq => (mem_filter.mp hq).2.1.ne_zero)
  have hpf := Nat.mem_primeFactors.mpr ⟨hP,hd,hnz⟩
  have hs : (cutoffProduct z).primeFactors = cutoffPrimes z :=
    Nat.primeFactors_prod (fun q hq => (mem_filter.mp hq).2.1)
  rw [hs] at hpf
  have ho : Odd p := (mem_filter.mp hpf).2.2
  obtain ⟨a,ha⟩ := ho
  have hR : (2:ℝ)<p := by exact_mod_cast (show 2<p by have := hP.two_le; omega)
  positivity

theorem lag_series_nonneg (s : ℕ) (hs : 0<s) : 0≤oddRamSeries (2^s-1) := by
  rw [oddRamSeries_shift_factor (mersenne_pos hs)]
  apply mul_nonneg twinPrimeConstant_nonneg
  unfold fullShiftEuler
  exact prod_nonneg fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have hPo := (mem_filter.mp hp).2
    have ht : (2:ℝ)<p := by
      exact_mod_cast (show 2<p by have := hpr.two_le; rcases hPo with ⟨a,ha⟩; omega)
    positivity

theorem pair_normalized {K N z : ℕ} {i j : Fin K} {C c mass : ℝ}
    (hN : 0<N) (hc : 0≤c) (hC : 0≤C) (hCt : C/2≤twinPrimeConstant)
    (hM : mass≤(3/8:ℝ)*N)
    (hRaw : corr N (diffFreq i j)≤c*(C*shiftEuler z (diffFreq i j)*mass))
    (hij : i≠j) :
    corr N (diffFreq i j)/((3/4:ℝ)*N) ≤ c*oddRamSeries (2^(lag i j)-1) := by
  let h := diffFreq i j
  have hh : 0<h := Nat.pos_of_ne_zero (GBLinnikWeightedEnergyCharges.sep_ne_zero hij)
  have hn : 0<(3/4:ℝ)*N := by positivity
  have he : 0≤shiftEuler z h := (shiftEuler_pos z h).le
  have hS := shiftEuler_le_oddRamSeries (z:=z) hh
  have hs := (mul_le_mul_of_nonneg_right hCt he).trans hS
  rw [series_lag i j] at hs
  apply (div_le_iff₀ hn).2
  have hF := mul_le_mul_of_nonneg_left hM (mul_nonneg hC he)
  have hF' := mul_le_mul_of_nonneg_left hF hc
  have hs' := mul_le_mul_of_nonneg_left hs hc
  have hs'' := mul_le_mul_of_nonneg_right hs' hn.le
  nlinarith only [hRaw,hF',hs'']

#print axioms lag_series_le
#print axioms pair_normalized
end GBLinnikEnergySingularBounds
