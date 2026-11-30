import GBLinnikWeightedModelEnergy
import GBLinnikMajorAnalyticCompactAngularRamanujan
import GBLinnikMinor

open MeasureTheory Finset Real
namespace GBLinnikWeightedModelRam
noncomputable section
open GBLinnikWeightedModelEnergy GBLinnikOuterActual
open LinnikMajorIndex GBLinnikSlabs GBLinnikMinor GBLinnikCircle
open GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikMajorAnalyticCompactDiscrete (moebiusRatio)

private lemma atomEnergy_twin {N : ℕ} (i : (ℕ × ℕ) × Bool) (β : ℝ) :
    atomEnergy N i β =
      ‖moebiusRatio i.1.1‖^2 *
        (rho N β * ‖shiftSpectrum (slab N) ((i.1.2:ℝ)/i.1.1+β)‖^2) := by
  have hShift : shiftSpectrum (slab N) ((center i:ℝ)+β) =
      shiftSpectrum (slab N) ((base i.1:ℝ)+β) := by
    rcases i with ⟨j,b⟩
    cases b
    · rfl
    · unfold center twin
      simp only [Prod.snd,ite_true]
      split
      · push_cast
        rw [show (base j:ℝ)+1/2+β=(base j:ℝ)+β+1/2 by ring,shift_half]
      · push_cast
        have h := shift_half (slab N) ((base j:ℝ)-1/2+β)
        rw [show (base j:ℝ)-1/2+β+1/2=(base j:ℝ)+β by ring] at h
        exact h.symm
  have hBase : (base i.1:ℝ)=(i.1.2:ℝ)/i.1.1 := by
    rcases i with ⟨⟨q,a⟩,b⟩
    exact base_cast q a
  simp only [atomEnergy,G,rho,norm_atom,norm_mul,mul_pow,hShift,hBase]
  ring

private def denR (N q : ℕ) : ℝ :=
  ∑ a ∈ reduced q, ∫ β in -(1/2:ℝ)..1/2,
     rho N β * ‖shiftSpectrum (slab N) ((a.val:ℝ)/q+β)‖^2

def FPair (N q : ℕ) : ℂ :=
  ∑ m : Fin (slab N), ∑ n : Fin (slab N),
    (((GBLinnikWeights.weight (slab N) m*GBLinnikWeights.weight (slab N) n:ℝ):ℂ)) *
      ram q (shFreq m-shFreq n)*rhoTransform N (shFreq m-shFreq n)

lemma denR_eq {N q : ℕ} (hN : 0<N) :
    denR N q = ((3:ℝ)*N/8)*(FPair N q).re := by
  unfold denR
  have hc (a : ZMod q) :
    Continuous (fun β : ℝ => rho N β * ‖shiftSpectrum (slab N) ((a.val:ℝ)/q+β)‖^2) := by
    exact (rho_continuous N).mul
      ((((shiftSpectrum_cont (slab N)).comp
        (continuous_const.add continuous_id)).norm).pow 2)
  rw [← intervalIntegral.integral_finsetSum (fun a _ => (hc a).intervalIntegrable _ _)]
  simp_rw [← Finset.mul_sum]
  have he := angular_square_integrated N (slab N) q
  have hR : (((3:ℝ)*N/8 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (3:ℝ)*N/8≠0 by positivity)
  have he' := (div_eq_iff hR).mp he
  have hC :
      (∫ β in -(1/2:ℝ)..1/2,
        rho N β * (∑ a ∈ reduced q, ‖shiftSpectrum (slab N) ((a.val:ℝ)/q+β)‖^2) : ℝ) =
      (∫ β in -(1/2:ℝ)..1/2,
        (rho N β:ℂ)*(∑ a ∈ reduced q, ((‖shiftSpectrum (slab N) ((a.val:ℝ)/q+β)‖^2:ℝ):ℂ))).re := by
    let f : ℝ→ℂ := fun β => (rho N β:ℂ) *
      (∑ a ∈ reduced q, ((‖shiftSpectrum (slab N) ((a.val:ℝ)/q+β)‖^2:ℝ):ℂ))
    have hF : Continuous f := by
      apply (Complex.continuous_ofReal.comp (rho_continuous N)).mul
      apply continuous_finsetSum
      intro a ha
      exact Complex.continuous_ofReal.comp
        (((shiftSpectrum_cont (slab N)).comp (continuous_const.add continuous_id)).norm.pow 2)
    have hB : -(1/2:ℝ)≤1/2 := by norm_num
    rw [intervalIntegral.integral_of_le hB, intervalIntegral.integral_of_le hB]
    have hI : IntegrableOn f (Set.Ioc (-(1/2:ℝ)) (1/2)) :=
      (hF.integrableOn_Icc (μ:=volume)).mono_set Set.Ioc_subset_Icc_self
    change _ = (∫ β in Set.Ioc (-(1/2:ℝ)) (1/2), f β).re
    refine Eq.trans ?_ (integral_re hI)
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    change rho N x*(∑ a∈reduced q, ‖shiftSpectrum (slab N) ((a.val:ℝ)/q+x)‖^2) =
      ((rho N x:ℂ)*(∑ a∈reduced q, ((‖shiftSpectrum (slab N) ((a.val:ℝ)/q+x)‖^2:ℝ):ℂ))).re
    simp only [Complex.mul_re,Complex.re_sum,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [hC,he']
  simp [FPair,Complex.mul_re,mul_comm]

set_option maxHeartbeats 1500000 in
theorem completed_eq {N Q : ℕ} (hN : 0<N) :
    completedEnergy N Q = ((3/4:ℝ)*N) *
      ∑ j : Fin ((Q+1)/2), ‖moebiusRatio (2*j.val+1)‖^2 * (FPair N (2*j.val+1)).re := by
  unfold completedEnergy
  simp_rw [atomEnergy_twin,intervalIntegral.integral_const_mul]
  rw [regroup Q (fun q a => ‖moebiusRatio q‖^2 *
    (∫ β in -(1/2:ℝ)..1/2,rho N β * ‖shiftSpectrum (slab N) ((a:ℝ)/q+β)‖^2))]
  have hDen (q : ℕ) : (∑ a ∈ reduced q, ‖moebiusRatio q‖^2 *
      (∫ β in -(1/2:ℝ)..1/2,rho N β * ‖shiftSpectrum (slab N) ((a.val:ℝ)/q+β)‖^2)) =
      ‖moebiusRatio q‖^2 * denR N q := by
    unfold denR
    rw [Finset.mul_sum]
  simp_rw [hDen,denR_eq hN]
  simp_rw [show ∀ (x y : ℝ), x*((3:ℝ)*N/8*y)=((3:ℝ)*N/8)*(x*y) by intros; ring]
  rw [← Finset.mul_sum]
  ring

#print axioms completed_eq
end
end GBLinnikWeightedModelRam
