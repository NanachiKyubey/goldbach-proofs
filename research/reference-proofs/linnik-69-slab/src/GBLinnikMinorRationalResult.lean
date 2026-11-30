import GBLinnikMinorRationalAmplitude
import GBLinnikMinorFullSpectrum
import GBLinnikPrimePower
import GBLinnikPaperInterface
import GBLinnikMajorAnalyticCompactRows104

open Real MeasureTheory Set Finset
namespace GBLinnikMinorRationalCaps
open GBLinnikMGlobPointwise GBLinnikSmallPhysicalParameters
open GBLinnikPrimePower GBLinnikSlabs GBLinnikCircle GBLinnikPaperInterface GBLinnikFourier
open GBLinnikMajorAnalyticCompletedZeros
noncomputable section

set_option maxHeartbeats 1000000 in
theorem spectrum_discrepancy {N : ℕ} (hn : baseN<N) (hsl : slab N≤139) (θ : ℝ) :
    ‖primeSpectrum N primeLog θ-primeSpectrum N ArithmeticFunction.vonMangoldt θ‖ ≤
      2*√(N:ℝ) := by
  unfold primeSpectrum GBLinnikCircle.spectrum sineCoeff
  rw [←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm (n : ℕ) :
      ‖((primeLog n*Real.sin (Real.pi*(n:ℝ)/N)^2:ℝ):ℂ)*wave n θ -
        ((ArithmeticFunction.vonMangoldt n*Real.sin (Real.pi*(n:ℝ)/N)^2:ℝ):ℂ)*wave n θ‖
      ≤ ArithmeticFunction.vonMangoldt n-primeLog n := by
    let s : ℝ := Real.sin (Real.pi*(n:ℝ)/N)^2
    have hs0 : 0≤s := sq_nonneg _
    have hs : s≤1 := by
      unfold s
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_one _) 2).trans_eq (by norm_num)
    have hw : ‖wave n θ‖=1 := by simp [wave,Complex.norm_exp,Complex.mul_re]
    have hδ : 0≤ArithmeticFunction.vonMangoldt n-primeLog n := sub_nonneg.mpr (primeLog_le n)
    have he : (((primeLog n*s:ℝ):ℂ)*wave n θ - ((ArithmeticFunction.vonMangoldt n*s:ℝ):ℂ)*wave n θ) =
        -((((ArithmeticFunction.vonMangoldt n-primeLog n)*s:ℝ):ℂ)*wave n θ) := by
      push_cast
      ring
    change ‖((primeLog n*s:ℝ):ℂ)*wave n θ - ((ArithmeticFunction.vonMangoldt n*s:ℝ):ℂ)*wave n θ‖ ≤ _
    rw [he,norm_neg,norm_mul,hw,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hδ hs0)]
    exact mul_le_of_le_one_right hδ hs
  refine (Finset.sum_le_sum (fun n _ => hterm n)).trans ?_
  calc
    _ ≤ ∑ n ∈ Finset.range (N+1), (ArithmeticFunction.vonMangoldt n-primeLog n) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
      · intro x _ _
        exact sub_nonneg.mpr (primeLog_le x)
    _ = _ := discrepancyMass N
    _ ≤ _ := powerMass_le hn hsl

theorem square_from_amplitude {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N)
    {r : Row} (hr : r.good) (hlo : r.lo≤N) (hhi : N≤r.hi) {S : ℂ}
    (hS : ‖S‖ ≤ (r.amp:ℝ)*((N:ℝ)^(3/4:ℝ)*Real.log N)) :
    ‖S‖^2/(2*E2 N) ≤ ((8000/7576:ℚ)^2*r.oldS2 : ℚ) := by
  let X := (N:ℝ)^(1/4:ℝ)
  let L := Real.log N
  have hnx := N_pos_real hN
  have hX : 0<X := by unfold X; positivity
  have h4 : X^4=(N:ℝ) := by unfold X; rw [← Real.rpow_natCast,←Real.rpow_mul hnx.le]; norm_num
  have h3 : X^3=(N:ℝ)^(3/4:ℝ) := by unfold X; rw [←Real.rpow_natCast,←Real.rpow_mul hnx.le]; norm_num
  have hXu := (root_bounds hr hlo hhi).2
  obtain ⟨hl,hu⟩ := log_bounds hr hlo hhi
  obtain ⟨_,_,_,_,_,_,_,_,_,hlp,_,hamp,_,hsq⟩ := hr
  have hLp : 0<L := (show 0<(r.logLo:ℝ) by exact_mod_cast hlp).trans_le hl
  have han : 0≤(r.amp:ℝ) := by exact_mod_cast hamp
  have hE : 2*E2 N = (3:ℝ)*N/4 :=
    twoE2_eq (show baseN<N from hN)
  have hYn : 0<2*E2 N := by rw [hE]; positivity
  have hS' : ‖S‖≤(r.amp:ℝ)*(X^3*L) := by rw [h3]; exact hS
  have hC : ‖S‖^2/(2*E2 N) ≤ (r.amp:ℝ)^2/(3/4)*X^2*L^2 := by
    apply (div_le_iff₀ hYn).mpr
    apply (pow_le_pow_left₀ (norm_nonneg _) hS' 2).trans_eq
    rw [hE,←h4]
    ring
  have hR : ‖S‖^2/(2*E2 N) ≤ (r.squareCap:ℝ) := by
    apply hC.trans
    unfold Row.squareCap
    push_cast
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX.le hXu 2) (by positivity))
      (pow_le_pow_left₀ hLp.le hu 2) (by positivity) (by positivity)
  exact hR.trans (by exact_mod_cast hsq)

/-- Whole-row true prime-only minor contribution, at exactly the frozen
signed odd-denominator cutoff plus its half-period twins. -/
theorem prime_minor_row (hGRH : rightNonvanishing) {N : ℕ}
    (hN : (2^13-2)*2^61+4*10^18<N) (hsl : slab N≤139)
    {r : Row} (hr : r∈rows) (hlo : r.lo≤N) (hhi : N≤r.hi) {θ : ℝ}
    (hsep : 8*((r.D:ℝ)/(N:ℝ))*(r.q:ℝ)^2<1)
    (hθ : θ∈Ioc (-((r.D:ℝ)/(N:ℝ))) (1-(r.D:ℝ)/(N:ℝ)))
    (hminor : θ∉LinnikMajorIndex.major r.q ((r.D:ℝ)/(N:ℝ))) :
    ‖primeSpectrum N primeLog θ‖^2/(2*E2 N) ≤ ((8000/7576:ℚ)^2*r.oldS2 : ℚ) := by
  have hmax : N≤2^143 := (GBLinnikMGlobPointwise.N_lt_of_dyadic_log hsl).le
  have hg := good_of_mem hr
  have hQ : 0<(r.q:ℝ) := by exact_mod_cast hg.2.2.1
  have hD : 16≤(r.D:ℝ) := by exact_mod_cast hg.2.2.2.1
  have hM : θ∉LinnikMajorIndex.major ⌊(r.q:ℝ)⌋₊ ((r.D:ℝ)/(N:ℝ)) := by
    simpa only [Nat.floor_natCast] using hminor
  have hΛ := GBLinnikMinorFullSpectrum.tapered_minor hGRH hN hmax hQ hD hsep hθ hM
  have hp := spectrum_discrepancy hN hsl θ
  have ht := norm_add_le (primeSpectrum N primeLog θ-primeSpectrum N ArithmeticFunction.vonMangoldt θ)
    (primeSpectrum N ArithmeticFunction.vonMangoldt θ)
  rw [sub_add_cancel] at ht
  apply square_from_amplitude hN hg hlo hhi
  exact ht.trans ((add_le_add hp hΛ).trans ((add_comm _ _).le.trans
    (analytic_amp_row hN hmax hg hlo hhi)))

/- Verify that all numeric rows use exactly the already frozen geometry. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem geometry_keys_match :
    rows.map (fun r => (r.slab,r.lo,r.hi,r.q,(r.D:ℚ))) =
    GBLinnikMajorAnalyticCompactRowScale.rows.map (fun (z,r) => (z,r.lo,r.hi,r.Q,r.delta)) := by
  decide +kernel

#print axioms spectrum_discrepancy
#print axioms square_from_amplitude
#print axioms prime_minor_row
#print axioms geometry_keys_match
end
end GBLinnikMinorRationalCaps
