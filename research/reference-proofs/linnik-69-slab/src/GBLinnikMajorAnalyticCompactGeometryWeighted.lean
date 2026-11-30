import GBLinnikMajorAnalyticCompactGeometryFull

open Set MeasureTheory Finset
namespace GBLinnikMajorAnalyticCompactGeometryPull
open LinnikMajorIndex
open GBLinnikMajorAnalyticCompactTwins GBLinnikMajorAnalyticCompactPrimePower
open GBLinnikMajorAnalyticCompactRiemann (discreteMain)
open GBLinnikMajorAnalyticCompactDiscrete (moebiusRatio)
open GBLinnikMajorAnalyticCompactRowsCharge GBLinnikMajorAnalyticCompactEndpointCaps
open GBLinnikMajorAnalyticCompactWeightedTail
open GBLinnikMajorAnalyticCompletedZeros
noncomputable section

def modelIntegrand (N : ℕ) (w : ℝ→ℂ) (i : (ℕ × ℕ) × Bool) (β : ℝ) : ℂ :=
  w ((center i:ℝ)+β) * (atom N i β)^2

def completeModel (N q : ℕ) (w : ℝ→ℂ) : ℂ :=
  ∑ i ∈ indices q, ∫ β in -(1/2:ℝ)..1/2, modelIntegrand N w i β

lemma atom_shift_continuous (N : ℕ) (i : (ℕ × ℕ) × Bool) :
    Continuous (fun β => atom N i (β-(center i:ℝ))) :=
  (atom_continuous N i).comp (continuous_id.sub continuous_const)

lemma weighted_piece_integrable {N q : ℕ} {L : ℝ} (hL : 0≤L) (hS : 8*L*(q:ℝ)^2<1)
    (w : ℝ→ℂ) (hw : Continuous w) (i : (ℕ × ℕ) × Bool) (hi : i∈indices q) :
    IntegrableOn (fun x => w x*(model N q L x)^2) (arc L i) := by
  have h := hw.mul ((atom_shift_continuous N i).pow 2)
  have h' := h.integrableOn_Icc (μ:=volume) (a:=(center i:ℝ)-L) (b:=(center i:ℝ)+L)
  refine (h'.mono_set Ioc_subset_Icc_self).congr_fun (fun x hx => ?_) measurableSet_Ioc
  rw [model_of_mem_arc hL hS hi hx]
  rfl

lemma weighted_pull {N q : ℕ} {L : ℝ} (hL : 0≤L) (hS : 8*L*(q:ℝ)^2<1)
    (w : ℝ→ℂ) (hw : Continuous w) :
    (∫ x in major q L, w x*(model N q L x)^2) =
      ∑ i ∈ indices q, ∫ β in -L..L, modelIntegrand N w i β := by
  let f : ℝ→ℂ := fun x => w x*(model N q L x)^2
  change (∫ x in ⋃ i ∈ indices q, arc L i, f x) = _
  rw [integral_biUnion_finset (s:=arc L) (f:=f) (indices q) (fun _ _ => measurableSet_Ioc) (arcs_disjoint hL hS)
    (fun i hi => weighted_piece_integrable hL hS w hw i hi)]
  apply Finset.sum_congr rfl
  intro i hi
  have ha : (center i:ℝ)-L≤(center i:ℝ)+L := by linarith
  have hb : -L≤L := by linarith
  unfold arc
  rw [←intervalIntegral.integral_of_le ha]
  have h := intervalIntegral.integral_comp_add_left f (a:=-L) (b:=L) (center i:ℝ)
  rw [show (center i:ℝ)+ -L=(center i:ℝ)-L by ring] at h
  rw [← h,intervalIntegral.integral_of_le hb,intervalIntegral.integral_of_le hb]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro β hβ
  have hx : (center i:ℝ)+β∈arc L i := by
    change (center i:ℝ)-L < (center i:ℝ)+β ∧ (center i:ℝ)+β≤(center i:ℝ)+L
    exact ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  unfold f modelIntegrand
  dsimp only
  rw [model_of_mem_arc hL hS hi hx,show (center i:ℝ)+β-(center i:ℝ)=β by ring]

lemma atom_loss {N : ℕ} {L : ℝ} (hL : 0≤L) (hL2 : L≤1/2)
    (w : ℝ→ℂ) (hw : Continuous w) (hW : ∀ x, ‖w x‖≤1) (i : (ℕ × ℕ) × Bool) :
    ‖(∫ β in -L..L, modelIntegrand N w i β) - (∫ β in -(1/2:ℝ)..1/2, modelIntegrand N w i β)‖ ≤
      (∫ β in -(1/2:ℝ)..-L, ‖moebiusRatio i.1.1*discreteMain N β‖^2) +
      (∫ β in L..1/2, ‖moebiusRatio i.1.1*discreteMain N β‖^2) := by
  let f := modelIntegrand N w i
  have hC : Continuous f := by
    unfold f modelIntegrand
    exact (hw.comp (continuous_const.add continuous_id)).mul ((atom_continuous N i).pow 2)
  have hAll : (∫ β in -(1/2:ℝ)..1/2,f β) =
      (∫ β in -(1/2:ℝ)..-L,f β)+(∫ β in -L..L,f β)+(∫ β in L..1/2,f β) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable _ _) (hC.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable _ _) (hC.intervalIntegrable _ _)]
  change ‖(∫ β in -L..L, f β) - (∫ β in -(1/2:ℝ)..1/2,f β)‖ ≤ _
  rw [hAll,show (∫ β in -L..L,f β)-((∫ β in -(1/2:ℝ)..-L,f β)+(∫ β in -L..L,f β)+(∫ β in L..1/2,f β)) =
    -((∫ β in -(1/2:ℝ)..-L,f β)+(∫ β in L..1/2,f β)) by ring,norm_neg]
  have hP (β : ℝ) : ‖f β‖≤‖moebiusRatio i.1.1*discreteMain N β‖^2 := by
    unfold f modelIntegrand
    rw [norm_mul,norm_pow,norm_atom]
    exact mul_le_of_le_one_left (sq_nonneg _) (hW _)
  have hCont : Continuous (fun β => ‖moebiusRatio i.1.1*discreteMain N β‖^2) := by
    have hc : Continuous (fun β => ‖atom N i β‖^2) := (atom_continuous N i).norm.pow 2
    simpa only [norm_atom] using hc
  have hB (a b : ℝ) (hab : a≤b) : ‖∫ β in a..b,f β‖ ≤
      ∫ β in a..b, ‖moebiusRatio i.1.1*discreteMain N β‖^2 :=
    (intervalIntegral.norm_integral_le_integral_norm hab).trans
      (intervalIntegral.integral_mono_on hab (hC.norm.intervalIntegrable _ _) (hCont.intervalIntegrable _ _)
        (fun x _ => hP x))
  exact (norm_add_le _ _).trans (add_le_add (hB _ _ (by linarith)) (hB _ _ hL2))

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.weighted_pull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.atom_loss
