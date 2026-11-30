import GBLinnikAngularMomentActual
import GBLinnikAngularMomentPoly
open Finset Real
namespace GBLinnikAngularMomentHistogram
open GBLinnikAngularFiniteRadii GBLinnikMajorAnalyticCompactGeometryPull

def momentCharge (K d q : ℕ) : ℚ :=
  let p := lump d (δQ K)
  (p.1*((num4 K q:ℚ)/(Wscale K:ℚ)^4) +
    p.2.1*((num2 K q:ℚ)/(Wscale K:ℚ)^2) + p.2.2*q.totient)/(q.totient:ℚ)^2

theorem term_moment {N K d q a : ℕ} (hN : 10^20≤N) (hK : 4≤K) (hd : d≤10)
    (hC : (2:ℝ)^K ≤ (101/800)*(N:ℝ)) :
    angularMean N K d q a ≤
      evalMoments (lump d (δQ K)) ‖GBLinnikCircle.shiftSpectrum K ((a:ℝ)/q)‖ := by
  let z := GBLinnikCircle.shiftSpectrum K ((a:ℝ)/q)
  have hπ : 7*π ≤ (22:ℝ) := by linarith [Real.pi_lt_d20]
  have hδ : zoneSlope K (101/800) ≤ (δQ K:ℝ) := by
    unfold zoneSlope δQ
    push_cast
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hπ (by norm_num)) (by positivity)
  have ha := exceptional_angular_envelope hN hK hd (by norm_num : (0:ℝ)≤101/800) hC
    (show ‖z‖≤‖z‖ from le_rfl) (show ‖z-1/5‖≤‖z-1/5‖ from le_rfl) hδ
  exact ha.trans (lump_sound _ _ _ _ hd (norm_nonneg _) (norm_nonneg _) (by unfold δQ; positivity))

theorem momentCharge_sound {N K d q : ℕ} (hN : 10^20≤N) (hK : 4≤K) (hd : d≤10)
    (hq : 0<q) (hC : (2:ℝ)^K ≤ (101/800)*(N:ℝ)) :
    (∑ a ∈ aSet q, angularMean N K d q a)/((q.totient:ℝ)^2) ≤ (momentCharge K d q : ℝ) := by
  have h := sum_le_sum (fun a (_ : a∈aSet q) => term_moment (a:=a) hN hK hd (q:=q) hC)
  apply (div_le_div_of_nonneg_right h (sq_nonneg (q.totient:ℝ))).trans
  apply le_of_eq
  unfold evalMoments momentCharge
  dsimp only
  push_cast
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,shift_second hK hq,shift_fourth hK hq]
  simp only [sum_const,nsmul_eq_mul,←Nat.totient_eq_card_coprime,aSet]
  ring

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.momentCharge_sound
