import GBLinnikMajorAnalyticCompactGeometryWeighted

open MeasureTheory Set Finset
namespace GBLinnikMajorAnalyticCompactGeometryPull
open LinnikMajorIndex
open GBLinnikMajorAnalyticCompactTwins GBLinnikMajorAnalyticCompactPrimePower
open GBLinnikMajorAnalyticCompactRiemann (discreteMain)
open GBLinnikMajorAnalyticCompactDiscrete (moebiusRatio)
open GBLinnikMajorAnalyticCompactRowsCharge GBLinnikMajorAnalyticCompactEndpointCaps
open GBLinnikMajorAnalyticCompactWeightedTail
open GBLinnikMajorAnalyticCompletedZeros

lemma weighted_extension_loss {N q : ℕ} {D : ℝ}
    (hL : 0≤D/(N:ℝ)) (hL2 : D/(N:ℝ)≤1/2)
    (hS : 8*(D/(N:ℝ))*(q:ℝ)^2<1)
    (w : ℝ→ℂ) (hw : Continuous w) (hW : ∀ x, ‖w x‖≤1) :
    let L := D/(N:ℝ)
    ‖(∫ β in major q L, w β*(model N q L β)^2)-completeModel N q w‖≤
      2*(∑ j : Fin ((q+1)/2),tailModel (N:=N) D (reduced (2*j.val+1))) := by
  intro L
  rw [weighted_pull hL hS w hw,completeModel,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => atom_loss hL hL2 w hw hW i).trans ?_)
  rw [regroup q (fun k _ =>
    (∫ β in -(1/2:ℝ)..-L, ‖moebiusRatio k*discreteMain N β‖^2) +
    (∫ β in L..1/2, ‖moebiusRatio k*discreteMain N β‖^2))]
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold tailModel
  rw [Finset.sum_add_distrib]
  congr 1 <;> symm <;> apply intervalIntegral.integral_finsetSum <;> intro a ha
  all_goals
    have cc : Continuous (fun β => ‖atom N ((2*j.val+1,0),false) β‖^2) :=
      (atom_continuous N _).norm.pow 2
    have he : Continuous (fun β => ‖moebiusRatio (2*j.val+1)*discreteMain N β‖^2) := by
      simpa only [norm_atom] using cc
    exact he.intervalIntegrable _ _

/-- The actual major integral can be replaced by the completed finite model
integral on the 104-row budget, with no unproved β extension or pullback. -/
theorem actual_replace_complete_all (i : Item) (hi : i ∈ certifiedItems) {N : ℕ}
    (hN : i.2.1.lo≤N) (hHi : N ≤ i.2.1.hi) (hGRH : rightNonvanishing)
    (w : ℝ→ℂ) (hc : Continuous w) (hw : ∀ x, ‖w x‖≤1) :
    let L := exactDelta i N/(N:ℝ)
    let q := exactQ i N
    ‖(∫ β in major q L, w β*(oddPrime N β)^2)-completeModel N q w‖/((3/4:ℝ)*N)
      ≤ (i.2.2.2.1:ℝ) := by
  intro L q
  let B := major q L
  let f : ℝ→ℂ := fun β => w β*(oddPrime N β)^2
  let g : ℝ→ℂ := fun β => w β*(model N q L β)^2
  obtain ⟨hL,hLu,hL10,hS⟩ := exact_radius_scales i hi hN hHi
  obtain ⟨h0,h1,hq⟩ := exactQ_bounds i hi hN hHi
  have hq1 : (q:ℝ) ≤ i.2.1.Q := by exact_mod_cast hq
  have hS' : 8*L*(q:ℝ)^2<1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq1 2) (by positivity : 0≤8*L)).trans_lt hS
  have hI : IntegrableOn f B := by
    have he : Continuous f := hc.mul ((prime_continuous N).pow 2)
    exact (he.integrableOn_Icc (μ:=volume) (a:=-L) (b:=1-L)).mono_set
      ((major_containment hL hS').trans Ioc_subset_Icc_self)
  have hJ : IntegrableOn g B := by
    unfold B major
    rw [integrableOn_finset_iUnion]
    exact weighted_piece_integrable hL hS' w hc
  have he : (∫ β in B, f β)-(∫ β in B, g β) =
      ∫ β in B, w β*((oddPrime N β)^2-(model N q L β)^2) := by
    rw [← integral_sub hI hJ]
    apply setIntegral_congr_fun (measurable_major q L)
    intro β _
    unfold f g
    ring
  have ht := actual_major_with_tail i hi hN hHi hGRH w hw
  have hX := weighted_extension_loss hL (hL10.trans (by norm_num)) hS' w hc hw
  have hb : 0≤(3/4:ℝ)*N := by positivity
  change ‖(∫ β in B, f β)-completeModel N q w‖/((3/4:ℝ)*N)≤_
  refine (div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub
    (∫ β in B, f β) (∫ β in B, g β) (completeModel N q w)) hb).trans ?_
  rw [add_div,he]
  exact (add_le_add_right (div_le_div_of_nonneg_right hX hb) _).trans ht

theorem actual_replace_complete_one (i : Item) (hi : i ∈ certifiedItems) {N : ℕ}
    (hN : i.2.1.lo≤N) (hHi : N ≤ i.2.1.hi) (hGRH : rightNonvanishing)
    (w : ℝ→ℂ) (hc : Continuous w) (hw : ∀ x, ‖w x‖≤1) :
    let L := exactDelta i N/(N:ℝ)
    ‖(∫ β in major 1 L, w β*(oddPrime N β)^2)-completeModel N 1 w‖/((3/4:ℝ)*N)
      ≤ (i.2.2.2.2:ℝ) := by
  intro L
  let B := major 1 L
  let f : ℝ→ℂ := fun β => w β*(oddPrime N β)^2
  let g : ℝ→ℂ := fun β => w β*(model N 1 L β)^2
  obtain ⟨hL,hLu,hL10,hS⟩ := exact_radius_scales i hi hN hHi
  have hS' : 8*L*((1:ℕ):ℝ)^2<1 := by push_cast; norm_num; linarith
  have hI : IntegrableOn f B := by
    have he : Continuous f := hc.mul ((prime_continuous N).pow 2)
    exact (he.integrableOn_Icc (μ:=volume) (a:=-L) (b:=1-L)).mono_set
      ((major_containment hL hS').trans Ioc_subset_Icc_self)
  have hJ : IntegrableOn g B := by
    unfold B major
    rw [integrableOn_finset_iUnion]
    exact weighted_piece_integrable hL hS' w hc
  have he : (∫ β in B, f β)-(∫ β in B, g β) =
      ∫ β in B, w β*((oddPrime N β)^2-(model N 1 L β)^2) := by
    rw [← integral_sub hI hJ]
    apply setIntegral_congr_fun (measurable_major 1 L)
    intro β _
    unfold f g
    ring
  have ht := actual_one_with_tail i hi hN hHi hGRH w hw
  have hX := weighted_extension_loss hL (hL10.trans (by norm_num)) hS' w hc hw
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,mul_zero,zero_add,add_zero] at hX
  have hb : 0≤(3/4:ℝ)*N := by positivity
  change ‖(∫ β in B, f β)-completeModel N 1 w‖/((3/4:ℝ)*N)≤_
  refine (div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub
    (∫ β in B, f β) (∫ β in B, g β) (completeModel N 1 w)) hb).trans ?_
  rw [add_div,he]
  exact (add_le_add_right (div_le_div_of_nonneg_right hX hb) _).trans ht

end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.actual_replace_complete_all
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.actual_replace_complete_one
