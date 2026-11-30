import GBLinnikMinorRationalExactRows
import GBLinnikRevisedBudget
import GBLinnikMajorAnalyticCompactGeometryFull

open Real MeasureTheory Set Finset
noncomputable section
namespace GBLinnikMinorRationalCaps
open GBLinnikMajorAnalyticCompactRowsCharge GBLinnikMajorAnalyticCompactEndpointCaps
open GBLinnikMajorAnalyticCompletedZeros
open GBLinnikSlabs GBLinnikPaperInterface GBLinnikMinorFullSpectrum
open GBLinnikMajorAnalyticCompactPrimePower GBLinnikCircle

lemma analyticAmp_mono_cut {N : ℕ} {q D q' D' : ℝ}
    (hq : 0<q) (hD : 16≤D) (hq' : q≤q') (hD' : D≤D') :
    analyticAmp N q' D' ≤ analyticAmp N q D := by
  have hD0 : 0<D := by linarith
  have hD0' : 0<D' := hD0.trans_le hD'
  have hD2 : 0<D^2-1 := by have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤16) hD 2; nlinarith
  have hD2' : D^2-1≤D'^2-1 :=
    sub_le_sub_right (pow_le_pow_left₀ hD0.le hD' _) _
  have hMinQ : 7*(N:ℝ)/(2*q')≤7*(N:ℝ)/(2*q) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hq' (by norm_num)
  have hMinD : (N:ℝ)/(2*π*D'*(D'^2-1))≤(N:ℝ)/(2*π*D*(D^2-1)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hD' (by positivity)) hD2'
      hD2.le (by positivity)
  unfold analyticAmp
  have hm := max_le_max hMinQ hMinD
  linarith only [hm]

set_option maxHeartbeats 2000000 in
theorem odd_prime_minor_exact_pair (hGRH : rightNonvanishing) {N : ℕ}
    (hN : baseN<N) (hsl : slab N≤139)
    (p : Row × Item) (hp : p ∈ exactRows) (hlo : p.1.lo≤N) (hhi : N≤p.1.hi)
    (hblo : p.2.2.1.lo≤N) (hbhi : N≤p.2.2.1.hi) {θ : ℝ}
    (hθ : θ∈Ioc (-(exactDelta p.2 N/(N:ℝ))) (1-exactDelta p.2 N/(N:ℝ)))
    (hminor : θ∉LinnikMajorIndex.major (exactQ p.2 N) (exactDelta p.2 N/(N:ℝ))) :
    ‖oddPrime N θ‖^2/(2*E2 N) ≤ ((8000/7576:ℚ)^2*p.1.oldS2 : ℚ) := by
  let r := exactSafeRow p.1 p.2
  have hi := (List.of_mem_zip hp).2
  have hr : r.good := good_safeRow p hp
  have hr0 : 0<(r.q:ℝ) := by exact_mod_cast hr.2.2.1
  have hd0 : 16≤(r.D:ℝ) := by exact_mod_cast hr.2.2.2.1
  obtain ⟨_,hqlo,hqhi⟩ := exactQ_bounds p.2 hi hblo hbhi
  obtain ⟨hL,_,_,hSep⟩ := exact_radius_scales p.2 hi hblo hbhi
  obtain ⟨hdL,hdlo,_⟩ := exact_delta_bounds p.2 hi hblo hbhi
  have hqlo' : (r.q:ℝ) ≤ exactQ p.2 N := by exact_mod_cast hqlo
  have hqhi' : (exactQ p.2 N:ℝ) ≤ p.2.2.1.Q := by exact_mod_cast hqhi
  have hdlo' : (r.D:ℝ) ≤ exactDelta p.2 N := by
    have hd : (0:ℤ) ≤ ⌊p.2.2.2.1.deltaLo⌋ := Int.floor_nonneg.mpr (by exact_mod_cast (show (0:ℝ)≤p.2.2.2.1.deltaLo by linarith))
    have hh : ((r.D:ℕ):ℚ) ≤ p.2.2.2.1.deltaLo := by
      change (((⌊p.2.2.2.1.deltaLo⌋ : ℤ).toNat:ℕ):ℚ) ≤ p.2.2.2.1.deltaLo
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hd]
      exact Int.floor_le _
    exact ((Rat.cast_le (K:=ℝ)).mpr hh).trans hdlo
  have hSep' : 8*(exactDelta p.2 N/(N:ℝ))*(exactQ p.2 N:ℝ)^2<1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqhi' 2)
      (by positivity : 0≤8*(exactDelta p.2 N/(N:ℝ)))).trans_lt hSep
  have hM : θ∉LinnikMajorIndex.major ⌊(exactQ p.2 N:ℝ)⌋₊ (exactDelta p.2 N/(N:ℝ)) := by
    simpa only [Nat.floor_natCast] using hminor
  have hmax : N≤2^143 := (GBLinnikMGlobPointwise.N_lt_of_dyadic_log hsl).le
  have hΛ := tapered_minor hGRH hN hmax (hr0.trans_le hqlo') (hd0.trans hdlo') hSep' hθ hM
  have hp' := odd_spectrum_discrepancy hN hmax θ
  have ht := norm_add_le (oddPrime N θ-primeSpectrum N ArithmeticFunction.vonMangoldt θ)
    (primeSpectrum N ArithmeticFunction.vonMangoldt θ)
  rw [sub_add_cancel] at ht
  apply square_from_amplitude hN hr (show r.lo≤N from hlo) (show N≤r.hi from hhi)
  exact ht.trans ((add_le_add hp' hΛ).trans ((add_comm _ _).le.trans
    ((analyticAmp_mono_cut hr0 hd0 hqlo' hdlo').trans (analytic_amp_row hN hmax hr hlo hhi))))

#print axioms odd_prime_minor_exact_pair
end GBLinnikMinorRationalCaps
