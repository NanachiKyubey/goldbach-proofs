import GBLinnikMajorAnalyticCompactGeometryRegroup

open MeasureTheory Set Finset
namespace GBLinnikMajorAnalyticCompactGeometryPull
open LinnikMajorIndex
open GBLinnikMajorAnalyticCompactTwins GBLinnikMajorAnalyticCompactPrimePower
open GBLinnikMajorAnalyticCompactRiemann (discreteMain)
open GBLinnikMajorAnalyticCompactDiscrete (moebiusRatio)
open GBLinnikMajorAnalyticCompactFullQ (arcNorm)
open GBLinnikMajorAnalyticCompactRowsCharge
open GBLinnikMajorAnalyticCompactEndpointCaps
open GBLinnikMajorAnalyticCompactGeneralCharge (modelCap)
open GBLinnikMajorAnalyticCompactAssembly (paramN)
open GBLinnikMajorAnalyticCompactWeightedTail (betaUnit)
open GBLinnikMajorAnalyticCompletedZeros
noncomputable section

lemma prime_continuous (N : ℕ) : Continuous (oddPrime N) := by
  unfold oddPrime
  apply continuous_finsetSum
  intro n _
  by_cases hp : n.Prime ∧ n≠2
  · simp only [ite_eq_left hp]
    apply continuous_const.mul
    unfold GBLinnikFourier.wave
    fun_prop
  · simp only [ite_eq_right hp]
    exact continuous_const

lemma major_integrable {N Q : ℕ} {L : ℝ} (hL : 0≤L) (hS : 8*L*(Q:ℝ)^2<1)
    (S : ℝ→ℂ) (hC : Continuous S) :
    IntegrableOn (fun x => ‖S x-model N Q L x‖^2) (major Q L) := by
  unfold major
  rw [integrableOn_finset_iUnion]
  exact fun i hi => local_integrable hL hS i hi S hC

lemma major_memLp {N Q : ℕ} {L : ℝ} (hL : 0≤L) (hS : 8*L*(Q:ℝ)^2<1)
    (S : ℝ→ℂ) (hC : Continuous S) :
    MemLp (fun x => ‖S x-model N Q L x‖) 2 (volume.restrict (major Q L)) := by
  have hm : AEStronglyMeasurable (fun x => ‖S x-model N Q L x‖) (volume.restrict (major Q L)) :=
    ((hC.measurable.sub (model_measurable N Q L)).norm).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).2
  simpa only [Real.norm_of_nonneg (norm_nonneg _), IntegrableOn] using major_integrable (N:=N) hL hS S hC

lemma major_error_pull {N Q : ℕ} {L : ℝ} (hL : 0≤L) (hS : 8*L*(Q:ℝ)^2<1) :
    (∫ x in major Q L, ‖oddLambda N x-model N Q L x‖^2) =
      2*(∑ j : Fin ((Q+1)/2), (arcNorm (reduced (2*j.val+1)) L (oddLambdaCentered N))^2) := by
  rw [major_error_flat hL hS, regroup Q (fun q a => ∫ β in -L..L,
    ‖oddLambda N ((base (q,a):ℝ)+β)-moebiusRatio q*discreteMain N β‖^2)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [base_cast]
  change (∑ a ∈ reduced (2*j.val+1), ∫ β in -L..L, ‖oddLambdaCentered N a β‖^2) =
    (arcNorm (reduced (2*j.val+1)) L (oddLambdaCentered N))^2
  rw [integral_centered,arcNorm]
  rw [Real.sq_sqrt]
  exact intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))

lemma major_model_pull {N Q : ℕ} {L : ℝ} (hL : 0≤L) (hS : 8*L*(Q:ℝ)^2<1) :
    (∫ x in major Q L, ‖model N Q L x‖^2) =
      2*(∑ j : Fin ((Q+1)/2), ∫ β in -L..L, ∑ _a ∈ reduced (2*j.val+1),
        ‖moebiusRatio (2*j.val+1)*discreteMain N β‖^2) := by
  rw [major_model_flat hL hS, regroup Q (fun q _ => ∫ β in -L..L,
    ‖moebiusRatio q*discreteMain N β‖^2)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  symm
  apply intervalIntegral.integral_finsetSum
  intro a _
  have ht : Continuous (fun β => ‖moebiusRatio (2*j.val+1)*discreteMain N β‖^2) := by
    have hc : Continuous (fun β => atom N ((2*j.val+1,0),false) β) := atom_continuous N _
    have cc : Continuous (fun β => ‖atom N ((2*j.val+1,0),false) β‖^2) := hc.norm.pow 2
    simpa [atom,phase] using cc
  exact ht.intervalIntegrable _ _

/-- Actual concrete union of odd reduced fractions and their half-period twins,
with the model defined by the unique index on each arc. No geometric
pullback or integrability is assumed here. -/
theorem actual_major_all (i : Item) (hi : i ∈ certifiedItems) {N : ℕ}
    (hN : i.2.1.lo≤N) (hHi : N ≤ i.2.1.hi) (hGRH : rightNonvanishing)
    (w : ℝ→ℂ) (hw : ∀ x, ‖w x‖≤1) :
    let L := exactDelta i N/(N:ℝ)
    let Q := i.2.1.Q
    let B := major Q L
    let M := model N Q L
    ‖∫ β in B, w β*((oddPrime N β)^2-(M β)^2)‖/((3/4:ℝ)*N)
      + modelCap Q*betaUnit (exactDelta i N) ≤ (i.2.2.2.1:ℝ) := by
  intro L Q B M
  obtain ⟨hL,hLu,hL10,hS⟩ := exact_radius_scales i hi hN hHi
  have h2 : 2*L≤1 := by linarith
  have hD := (exact_delta_bounds i hi hN hHi).2.1
  have hc : ∀ (j : Fin ((Q+1)/2)) a, a∈reduced (2*j.val+1) → a.val.Coprime (2*j.val+1) := by
    intro j a ha
    letI : NeZero (2*j.val+1) := ⟨by omega⟩
    exact mem_reduced.mp ha
  have he1 := major_integrable (N:=N) hL hS _ (oddLambda_continuous N)
  have he2 := major_memLp (N:=N) hL hS _ (prime_continuous N)
  have he3 : MemLp (fun β => ‖M β‖) 2 (volume.restrict B) := by
    simpa only [Pi.zero_apply,zero_sub,norm_neg] using
      major_memLp (N:=N) hL hS (0:ℝ→ℂ) continuous_zero
  exact major_rows_all i hi hN hHi hGRH hL h2 hLu hD B (measurable_major _ _)
    (fun j => reduced (2*j.val+1)) hc M w (model_measurable _ _ _)
    (ae_of_all _ hw) he1 he2 he3 (by simpa only [sub_eq_add_neg,add_comm] using major_containment hL hS)
    (major_error_pull hL hS) (major_model_pull hL hS)

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.actual_major_all
