import GBLinnikOuterCharges
import GBLinnikDyadicPaddedCaps
import GBLinnikWeightedModelEnergy

open Finset MeasureTheory
noncomputable section
namespace GBLinnikOuterPaddedGateway
open GBLinnikOuterCharges GBLinnikDyadicPaddedCaps GBLinnikOddCirclePeriod
open GBLinnikMajorAnalyticCompactOddFrozen
open GBLinnikRevisedBudget GBLinnikTableSlack GBLinnikTableArithmetic
open GBLinnikTableInterface GBLinnikTable GBLinnikStrictBudget
open GBLinnikFrozenAssembly GBLinnikSlabs GBLinnikPaperInterface
open GBLinnikMajorAnalyticCompactRowsCharge
open GBLinnikMajorAnalyticCompactEndpointCaps GBLinnikWeightedModelEnergy
open GBLinnikOuterActual GBLinnikOuterCoreTail LinnikMajorIndex

private theorem adjust_cell (r : Record) : (adjust r).cell = r.cell := by
  unfold adjust
  split <;> rfl

private theorem adjust_degree (r : Record) : (adjust r).degree = r.degree := by
  unfold adjust
  split <;> rfl

private theorem adjust_budget (r : Record) :
    (adjust r).toBudget = {r.toBudget with dyadic := (adjust r).toBudget.dyadic} := by
  unfold adjust
  split <;> rfl

private theorem entry_adjust {c : Cell} (hc : c ∈ valid) :
    entry revisedPadded c = adjust (entry revisedTable c) := by
  have hm : lookup revisedPadded c = (lookup revisedTable c).map adjust := by
    simp only [lookup, revisedPadded, List.find?_map, Function.comp_def, adjust_cell]
  have h := revised_checked c hc
  cases ht : lookup revisedTable c with
  | none => simp [ht] at h
  | some a => simp [entry,hm,ht]

set_option maxHeartbeats 2000000 in
/-- The exact final statement with the new certified dyadic budget column.
The three actual inequalities remain explicit, unchanged except for the
per-cell dyadic allowance. -/
theorem frozen_from_padded_remaining
    (h : printedGRH → ∀ N c, baseN < N → Even N →
      slab N ∈ Finset.Icc 71 139 → admissibleCell N c →
      ∀ p : Record × Item, p.1 ∈ manuscriptTable → p.2 ∈ certifiedItems →
      entry revisedTable c = revise p →
      remainingWithDyadic N p (adjust (revise p)).toBudget.dyadic) : frozen := by
  apply frozen_from_actual_odd_integral
  intro hG N hN hEven hSlab
  let c := index N
  have hc : admissibleCell N c := index_spec N hN hSlab
  let r := entry revisedPadded c
  obtain ⟨hd,hD,hC,hU,hB⟩ := checked_spec revised_padded_checked hc.1
  obtain ⟨p,hp,hi,hSl',hn,hl,hu,hr,hH⟩ := entry_analytic_key hc
  have ha : r = adjust (revise p) := (entry_adjust hc.1).trans (congrArg adjust hr)
  obtain ⟨_,hD',hC',_,_⟩ := checked_spec revised_checked hc.1
  rw [hr] at hD' hC'
  have hL : 4 ≤ slab N := (by decide : 4 ≤ 71).trans (Finset.mem_Icc.mp hSlab).1
  have hg := charges_bound_with_dyadic hN hEven hp hi hSl' hn hl hu hL hD' hC'
    (by change ((revise p).cutoff : ℝ) ≤ 1; exact_mod_cast hH) hG
    (h hG N c hN hEven hSlab hc p hp hi hr)
  obtain ⟨e,he,hj⟩ := hg
  have hE : e≤r.toBudget.energy := by
    rw [ha,adjust_budget]
    exact he
  have hI : 1-r.toBudget.analyticLoss e≤
      (∫ t in (0:ℝ)..1, f N r.degree t).re/(2*E2 N) := by
    rw [ha,adjust_degree,adjust_budget]
    exact hj
  have hLoss := r.toBudget.loss_le_charge hC hU hE
  have hC99 : ((99/100:ℚ):ℝ) < (6749/6750:ℝ) := by norm_num
  refine ⟨r.degree,hd,hD,?_⟩
  have hh := show (1/6750:ℝ) < (∫ t in (0:ℝ)..1, f N r.degree t).re/(2*E2 N) by
    linarith only [hC99,hB,hI,hLoss]
  simpa only [f,weight,mul_assoc] using hh

set_option maxHeartbeats 2000000 in
/-- The exact final statement with the new certified dyadic budget column.
The three actual inequalities remain explicit, unchanged except for the
per-cell dyadic allowance. -/
theorem frozen_from_padded_completed
    (h : printedGRH → ∀ N c, baseN < N → Even N →
      slab N ∈ Finset.Icc 71 139 → admissibleCell N c →
      ∀ p : Record × Item, p.1 ∈ manuscriptTable → p.2 ∈ certifiedItems →
      entry revisedTable c = revise p →
      remainingWithModel N p (adjust (revise p)).toBudget.dyadic
        (completedEnergy N (exactQ p.2 N))) : frozen := by
  apply frozen_from_actual_odd_integral
  intro hG N hN hEven hSlab
  let c := index N
  have hc : admissibleCell N c := index_spec N hN hSlab
  let r := entry revisedPadded c
  obtain ⟨hd,hD,hC,hU,hB⟩ := checked_spec revised_padded_checked hc.1
  obtain ⟨p,hp,hi,hSl',hn,hl,hu,hr,hH⟩ := entry_analytic_key hc
  have ha : r = adjust (revise p) := (entry_adjust hc.1).trans (congrArg adjust hr)
  obtain ⟨_,hD',hC',_,_⟩ := checked_spec revised_checked hc.1
  rw [hr] at hD' hC'
  have hL : 4 ≤ slab N := (by decide : 4 ≤ 71).trans (Finset.mem_Icc.mp hSlab).1
  obtain ⟨q0,q1,q2⟩ := exactQ_bounds p.2 hi hl hu
  obtain ⟨hRadius,hRadiusUpper,hRadius10,hSep⟩ := exact_radius_scales p.2 hi hl hu
  have hqcap : (exactQ p.2 N:ℝ) ≤ p.2.2.1.Q := by exact_mod_cast q2
  have hGeom : 8*(exactDelta p.2 N/(N:ℝ))*(exactQ p.2 N:ℝ)^2 < 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqcap 2)
      (by positivity : 0≤8*(exactDelta p.2 N/(N:ℝ)))).trans_lt hSep
  have hModel := weighted_energy_tail hL hRadius (hRadius10.trans (by norm_num)) hGeom
  have hg := charges_bound_with_model hN hEven hp hi hSl' hn hl hu hL hD' hC'
    (by change ((revise p).cutoff : ℝ) ≤ 1; exact_mod_cast hH) hG hModel
    (h hG N c hN hEven hSlab hc p hp hi hr)
  obtain ⟨e,he,hj⟩ := hg
  have hE : e≤r.toBudget.energy := by
    rw [ha,adjust_budget]
    exact he
  have hI : 1-r.toBudget.analyticLoss e≤
      (∫ t in (0:ℝ)..1, f N r.degree t).re/(2*E2 N) := by
    rw [ha,adjust_degree,adjust_budget]
    exact hj
  have hLoss := r.toBudget.loss_le_charge hC hU hE
  have hC99 : ((99/100:ℚ):ℝ) < (6749/6750:ℝ) := by norm_num
  refine ⟨r.degree,hd,hD,?_⟩
  have hh := show (1/6750:ℝ) < (∫ t in (0:ℝ)..1, f N r.degree t).re/(2*E2 N) by
    linarith only [hC99,hB,hI,hLoss]
  simpa only [f,weight,mul_assoc] using hh

#print axioms frozen_from_padded_remaining
#print axioms frozen_from_padded_completed
end GBLinnikOuterPaddedGateway
