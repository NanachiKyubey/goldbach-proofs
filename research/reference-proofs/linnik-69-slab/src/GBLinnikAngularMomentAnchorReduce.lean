import GBLinnikAngularMomentAnchorPoly
import GBLinnikAngularMomentSpectrumGap
import GBLinnikAngularMomentQ31Caps
open Finset
namespace GBLinnikAngularMomentHistogram
open GBLinnikAngularFiniteRadii GBLinnikCircle GBLinnikMajorAnalyticCompactGeometryPull

def anchorScale (A K : ℕ) : ℚ := (Wscale A:ℚ)/(Wscale K:ℚ)
def anchorExtra (A K : ℕ) : ℚ := 3*((max K A - min K A:ℕ):ℚ)/(Wscale K:ℚ)
def anchorCoeffs (A K d : ℕ) : ℚ × ℚ × ℚ :=
  anchorLump d (anchorScale A K) (anchorExtra A K) (δQ K)

theorem scale_pos {A K : ℕ} (hA : 4≤A) (hK : 4≤K) : 0<anchorScale A K := by
  have h₁ : 0<Wscale A := by unfold Wscale; omega
  have h₂ : 0<Wscale K := by unfold Wscale; omega
  unfold anchorScale
  positivity

theorem anchorCoeffs_nonneg {A K d : ℕ} :
    0 ≤ (anchorCoeffs A K d).1 ∧
    0 ≤ (anchorCoeffs A K d).2.1 ∧
    0 ≤ (anchorCoeffs A K d).2.2 := by
  unfold anchorCoeffs anchorLump anchorMomentsQ anchorScale anchorExtra δQ
  split_ifs <;> exact ⟨by positivity,by positivity,by positivity⟩

theorem anchorTerm {N A K d q a : ℕ}
    (hN : 10^20≤N) (hA : 4≤A) (hK : 4≤K) (hd : d≤10)
    (hC : (2:ℝ)^K ≤ (101/800)*(N:ℝ)) :
    angularMean N K d q a ≤
      evalMoments (anchorCoeffs A K d) ‖shiftSpectrum A ((a:ℝ)/q)‖ := by
  let t := (a:ℝ)/q
  let z := shiftSpectrum K t
  have hπ : 7*Real.pi ≤ (22:ℝ) := by linarith [Real.pi_lt_d20]
  have hδ : zoneSlope K (101/800) ≤ (δQ K:ℝ) := by
    unfold zoneSlope δQ
    push_cast
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hπ (by norm_num)) (by positivity)
  have ha := exceptional_angular_envelope hN hK hd (by norm_num : (0:ℝ)≤101/800) hC
    (show ‖z‖≤‖z‖ from le_rfl) (show ‖z-1/5‖≤‖z-1/5‖ from le_rfl) hδ
  apply ha.trans
  have hExtra : 0≤anchorExtra A K := by unfold anchorExtra; positivity
  have hSlope : 0≤δQ K := by unfold δQ; positivity
  apply anchorLump_sound d ‖z‖ ‖z-1/5‖ ‖shiftSpectrum A t‖ _ _ _ hd
    (norm_nonneg _) (norm_nonneg _) (scale_pos hA hK) hExtra hSlope
  unfold anchorScale anchorExtra
  push_cast
  have hb := norm_anchor hA hK t
  rw [add_div, mul_div_right_comm] at hb
  exact hb

noncomputable def anchorMomentR (qs : Finset ℕ) (A j : ℕ) : ℝ :=
  ∑ q ∈ qs, (∑ a ∈ aSet q, ‖shiftSpectrum A ((a:ℝ)/q)‖^j)/((q.totient:ℝ)^2)

theorem anchorAggregate {N A K d : ℕ} (qs : Finset ℕ)
    (hN : 10^20≤N) (hA : 4≤A) (hK : 4≤K) (hd : d≤10)
    (hC : (2:ℝ)^K ≤ (101/800)*(N:ℝ)) :
    let p := anchorCoeffs A K d
    ∑ q ∈ qs, actualQ N K d q ≤
      (p.1:ℝ)*anchorMomentR qs A 4+(p.2.1:ℝ)*anchorMomentR qs A 2+
        (p.2.2:ℝ)*anchorMomentR qs A 0 := by
  let p := anchorCoeffs A K d
  calc
    _ ≤ ∑ q ∈ qs, (∑ a ∈ aSet q, evalMoments p ‖shiftSpectrum A ((a:ℝ)/q)‖)/((q.totient:ℝ)^2) := by
      apply sum_le_sum
      intro q hq
      exact div_le_div_of_nonneg_right
        (sum_le_sum fun a _ => anchorTerm (A:=A) (a:=a) (q:=q) hN hA hK hd hC) (sq_nonneg _)
    _ = _ := by
      unfold anchorMomentR evalMoments
      rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
      apply sum_congr rfl
      intro q hq
      rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,add_div,add_div]
      simp [mul_div_assoc]
      ring

theorem anchorAggregate_le {N A K d : ℕ}
    (hN : 10^20≤N) (hA : 4≤A) (hK : 4≤K) (hd : d≤10)
    (hC : (2:ℝ)^K ≤ (101/800)*(N:ℝ)) (C₀ C₂ C₄ : ℚ)
    (h₀ : anchorMomentR (momentSet31 K) A 0 ≤ (C₀:ℝ))
    (h₂ : anchorMomentR (momentSet31 K) A 2 ≤ (C₂:ℝ))
    (h₄ : anchorMomentR (momentSet31 K) A 4 ≤ (C₄:ℝ)) :
    let p := anchorCoeffs A K d
    ∑ q ∈ momentSet31 K, actualQ N K d q ≤
      ((p.1*C₄+p.2.1*C₂+p.2.2*C₀:ℚ):ℝ) := by
  refine (anchorAggregate _ hN hA hK hd hC).trans ?_
  have ⟨ha,hb,hc⟩ := anchorCoeffs_nonneg (A:=A) (K:=K) (d:=d)
  push_cast
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₄ (by exact_mod_cast ha))
    (mul_le_mul_of_nonneg_left h₂ (by exact_mod_cast hb))) (mul_le_mul_of_nonneg_left h₀ (by exact_mod_cast hc))

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.anchorAggregate_le
