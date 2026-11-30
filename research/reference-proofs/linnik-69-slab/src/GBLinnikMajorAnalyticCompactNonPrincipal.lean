import GBLinnikMajorAnalyticCompactQ1Mean

open MeasureTheory Finset
namespace GBLinnikMajorAnalyticCompactGeometryPull
open LinnikMajorIndex
open GBLinnikCircle GBLinnikFourier GBLinnikMajor GBLinnikMinor
open GBLinnikMajorAnalyticCompactRiemann (discreteMain)
open GBLinnikMajorAnalyticCompactDiscrete (moebiusRatio)

set_option maxHeartbeats 450000
noncomputable section

def angular (K d q a : ℕ) (β : ℝ) : ℝ :=
  ‖shiftedPolynomial d (shiftSpectrum K ((a:ℝ)/q+β))‖

def rho (N : ℕ) (β : ℝ) : ℝ := ‖discreteMain N β‖^2

def angularMean (N K d q a : ℕ) : ℝ :=
  (∫ β in -(1/2:ℝ)..1/2, angular K d q a β*rho N β)/((3:ℝ)*N/8)

def denominatorMass (N K d q : ℕ) : ℝ :=
  ‖moebiusRatio q‖^2 * ∑ a ∈ reduced q, angularMean N K d q a.val

lemma angular_bounds {K d q a : ℕ} (hK : 4≤K) (hd : d≤10) (β : ℝ) :
    0≤angular K d q a β ∧ angular K d q a β≤‖shiftSpectrum K ((a:ℝ)/q+β)‖^2 := by
  let z := shiftSpectrum K ((a:ℝ)/q+β)
  have hz : ‖z‖≤1 := norm_shift K hK _
  have hD := shift_disk K hK ((a:ℝ)/q+β)
  refine ⟨norm_nonneg _,?_⟩
  exact poly_bound hd hz hD

lemma angular_continuous (K d q a : ℕ) : Continuous (angular K d q a) := by
  have hG : Continuous (fun β : ℝ => shiftSpectrum K ((a:ℝ)/q+β)) :=
    (shiftSpectrum_cont K).comp (continuous_const.add continuous_id)
  unfold angular shiftedPolynomial
  fun_prop

lemma rho_continuous (N : ℕ) : Continuous (rho N) := by
  have hG : Continuous (fun β => ‖atom N ((1,0),false) β‖^2) := (atom_continuous N _).norm.pow 2
  have h1 : moebiusRatio 1=1 := by norm_num [moebiusRatio]
  change Continuous (fun β => ‖discreteMain N β‖^2)
  simpa only [norm_atom,h1,one_mul] using hG

lemma angular_twin {N K d : ℕ} (i : (ℕ × ℕ) × Bool) (β : ℝ) :
    ‖modelIntegrand N (circleWeight N K d) i β‖ =
    ‖moebiusRatio i.1.1‖^2*
      (angular K d i.1.1 i.1.2 β*rho N β) := by
  have hShift : shiftSpectrum K ((center i:ℝ)+β) = shiftSpectrum K ((base i.1:ℝ)+β) := by
    rcases i with ⟨j,b⟩
    cases b
    · rfl
    · unfold center twin
      simp only [Prod.snd,ite_true]
      split
      · push_cast
        rw [show (base j:ℝ)+1/2+β=(base j:ℝ)+β+1/2 by ring,shift_half]
      · push_cast
        have h := shift_half K ((base j:ℝ)-1/2+β)
        rw [show (base j:ℝ)-1/2+β+1/2=(base j:ℝ)+β by ring] at h
        exact h.symm
  have hBase : (base i.1:ℝ)=(i.1.2:ℝ)/i.1.1 := by
    rcases i with ⟨⟨q,a⟩,b⟩
    exact base_cast q a
  simp only [modelIntegrand,circleWeight,angular,rho,norm_mul,GBLinnikMajor.wave_norm,
    mul_one,norm_pow,norm_atom,mul_pow,hShift,hBase]
  ac_rfl

lemma angular_atom_bound {N K d : ℕ} (i : (ℕ × ℕ) × Bool) :
    ‖∫ β in -(1/2:ℝ)..1/2, modelIntegrand N (circleWeight N K d) i β‖ ≤
      ((3:ℝ)*N/8)*(‖moebiusRatio i.1.1‖^2*angularMean N K d i.1.1 i.1.2) := by
  have hh := intervalIntegral.norm_integral_le_integral_norm
    (f:=modelIntegrand N (circleWeight N K d) i) (μ:=volume) (show -(1/2:ℝ)≤1/2 by norm_num)
  by_cases hN : N=0
  · subst N
    have hz : ∀ β, discreteMain 0 β=0 := by intro β; simp [discreteMain]
    simpa [angular_twin,hz,rho] using hh
  apply hh.trans_eq
  simp_rw [angular_twin]
  rw [intervalIntegral.integral_const_mul]
  unfold angularMean
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN
  field_simp
  <;> ring

/-- Absolute mass of completed model on each odd denominator. The two
twins contribute the same coefficient, and the normalization 2E₂ cancels
their multiplicity. -/
theorem angular_denominator_contraction (N K d Q : ℕ) :
    (∑ i ∈ indices Q, ‖∫ β in -(1/2:ℝ)..1/2,
      modelIntegrand N (circleWeight N K d) i β‖) ≤
      ((3/4:ℝ)*N)*(∑ j : Fin ((Q+1)/2),denominatorMass N K d (2*j.val+1)) := by
  refine (Finset.sum_le_sum fun i _ => angular_atom_bound i).trans_eq ?_
  rw [regroup Q (fun q a => ((3:ℝ)*N/8)*(‖moebiusRatio q‖^2*angularMean N K d q a))]
  unfold denominatorMass
  simp_rw [←Finset.mul_sum]
  ring

/-- The identical bound for just the nonprincipal major atoms. Both sides
exclude exactly the two principal arcs, not merely one of their twins. -/
theorem angular_nonprincipal_contraction (N K d Q : ℕ) :
    (∑ i ∈ (indices Q).filter (fun i => 1 < i.1.1), ‖∫ β in -(1/2:ℝ)..1/2,
      modelIntegrand N (circleWeight N K d) i β‖) ≤
      ((3/4:ℝ)*N)*(∑ j : Fin ((Q+1)/2),
        if 1<2*j.val+1 then denominatorMass N K d (2*j.val+1) else 0) := by
  refine (Finset.sum_le_sum fun i _ => angular_atom_bound i).trans_eq ?_
  rw [Finset.sum_filter, regroup Q (fun q a =>
    if 1 < q then ((3:ℝ)*N/8)*(‖moebiusRatio q‖^2*angularMean N K d q a) else 0)]
  have he (q : ℕ) :
      (∑ a ∈ reduced q, if 1 < q then ((3:ℝ)*N/8)*(‖moebiusRatio q‖^2*angularMean N K d q a.val) else 0)
      = ((3:ℝ)*N/8)*(if 1 < q then denominatorMass N K d q else 0) := by
    by_cases h : 1 < q
    · unfold denominatorMass
      simp only [if_pos h,← Finset.mul_sum]
    · simp [h]
  simp_rw [he,←Finset.mul_sum]
  ring

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.angular_nonprincipal_contraction
