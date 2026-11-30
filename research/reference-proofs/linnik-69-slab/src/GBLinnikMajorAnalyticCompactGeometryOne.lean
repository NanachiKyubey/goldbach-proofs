import GBLinnikMajorAnalyticCompactGeometryRows

open MeasureTheory Set Finset
namespace GBLinnikMajorAnalyticCompactGeometryPull
open LinnikMajorIndex
open GBLinnikMajorAnalyticCompactTwins GBLinnikMajorAnalyticCompactPrimePower
open GBLinnikMajorAnalyticCompactRiemann (discreteMain)
open GBLinnikMajorAnalyticCompactDiscrete (moebiusRatio)
open GBLinnikMajorAnalyticCompactFullQ (arcNorm)
open GBLinnikMajorAnalyticCompactRowsCharge GBLinnikMajorAnalyticCompactEndpointCaps
open GBLinnikMajorAnalyticCompactWeightedTail (betaUnit)
open GBLinnikMajorAnalyticCompletedZeros
noncomputable section

lemma indices_one : indices 1 = {((1,0),false),((1,0),true)} := by decide +kernel

lemma major_one_volume {L : ℝ} (hL : 0≤L) (hS : 8*L*(1:ℝ)^2<1) :
    volume.real (major 1 L) = 4*L := by
  have hi : ((1,0),false) ∈ indices 1 := by rw [indices_one]; simp
  have hj : ((1,0),true) ∈ indices 1 := by rw [indices_one]; simp
  have hDis := arcs_disjoint (Q:=1) hL (by exact_mod_cast hS) hi hj
    (by decide : ((1,0),false)≠((1,0),true))
  have hEq : major 1 L = arc L ((1,0),false) ∪ arc L ((1,0),true) := by
    ext x
    simp only [major,indices_one,mem_iUnion,Finset.mem_insert,Finset.mem_singleton,Set.mem_union]
    constructor
    · rintro ⟨i,hi,hx⟩
      rcases hi with rfl|rfl
      · exact Or.inl hx
      · exact Or.inr hx
    · intro h
      rcases h with h|h
      · exact ⟨_,Or.inl rfl,h⟩
      · exact ⟨_,Or.inr rfl,h⟩
  rw [measureReal_def,hEq,measure_union hDis measurableSet_Ioc]
  unfold arc
  rw [Real.volume_Ioc,Real.volume_Ioc,ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  rw [ENNReal.toReal_ofReal (by linarith),ENNReal.toReal_ofReal (by linarith)]
  ring

/-- The actual 0 and 1/2 arcs, with the local prime-power bound and the
exact row radius. -/
theorem actual_major_one (i : Item) (hi : i ∈ certifiedItems) {N : ℕ}
    (hN : i.2.1.lo≤N) (hHi : N ≤ i.2.1.hi) (hGRH : rightNonvanishing)
    (w : ℝ→ℂ) (hw : ∀ x, ‖w x‖≤1) :
    let L := exactDelta i N/(N:ℝ)
    let B := major 1 L
    let M := model N 1 L
    ‖∫ β in B, w β*((oddPrime N β)^2-(M β)^2)‖/((3/4:ℝ)*N)
      + betaUnit (exactDelta i N) ≤ (i.2.2.2.2:ℝ) := by
  intro L B M
  obtain ⟨hL,hLu,hL10,_⟩ := exact_radius_scales i hi hN hHi
  have h2 : 2*L≤1 := by linarith
  have hS : 8*L*((1:ℕ):ℝ)^2<1 := by push_cast; norm_num; linarith
  have hD := (exact_delta_bounds i hi hN hHi).2.1
  have he1 := major_integrable (N:=N) hL hS _ (oddLambda_continuous N)
  have he2 := major_memLp (N:=N) hL hS _ (prime_continuous N)
  have he3 : MemLp (fun β => ‖M β‖) 2 (volume.restrict B) := by
    simpa only [Pi.zero_apply,zero_sub,norm_neg] using
      major_memLp (N:=N) hL hS (0:ℝ→ℂ) continuous_zero
  have hMe : volume (major 1 L) ≠ ⊤ := ne_of_lt ((measure_mono (major_containment hL hS)).trans_lt measure_Ioc_lt_top)
  letI : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hMe
  have hErr := major_error_pull (N:=N) hL hS
  have hMod := major_model_pull (N:=N) hL hS
  have he : ((1+1)/2:ℕ)=1 := by decide
  simp only [he,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,mul_zero,zero_add,add_zero] at hErr hMod
  have hVol : volume.real B≤4*L := (major_one_volume hL (by exact_mod_cast hS)).le
  exact major_rows_one i hi hN hHi hGRH hL h2 hLu hD B (measurable_major _ _)
    (reduced 1) M w (ae_of_all _ hw) he1 he2 he3 hVol hErr hMod

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.actual_major_one
