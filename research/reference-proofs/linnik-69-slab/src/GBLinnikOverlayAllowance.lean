import GBLinnikOverlayFinalGateway

open MeasureTheory Set Finset
noncomputable section
namespace GBLinnikOverlayAllowance
open GBLinnikPolygon.Batch GBLinnikRootPolygonBridge GBLinnikDyadicOverlayGate
open GBLinnikMinorDyadicMerge GBLinnikOuterActual GBLinnikOuterCharges
open GBLinnikOddCirclePeriod GBLinnikWeightedModelEnergy
open GBLinnikOverlayFinalGateway
open GBLinnikDyadicPaddedOverlay GBLinnikDyadicPaddedCaps
open GBLinnikMajorAnalyticCompactOddFrozen
open GBLinnikRevisedBudget GBLinnikTableSlack GBLinnikTableArithmetic
open GBLinnikTableInterface GBLinnikTable GBLinnikStrictBudget
open GBLinnikFrozenAssembly GBLinnikSlabs GBLinnikPaperInterface
open GBLinnikMajorAnalyticCompactRowsCharge GBLinnikMajorAnalyticCompactEndpointCaps
open GBLinnikMajorAnalyticCompletedZeros
open LinnikMajorIndex (major)
open GBLinnikMajorAnalyticCompactGeometryPull (measurable_major)


def angularWithAllowance (N : ℕ) (p : Record × Item) : Prop :=
  let r := revise p; let L := exactDelta p.2 N/(N:ℝ); let q := exactQ p.2 N
  outsideCharge N r.degree q L (major q L) (major 1 L) ≤
    (r.toBudget.exceptionalMajor+r.toBudget.remainingMajor+4/1000)*((3/4:ℝ)*N)

def energyTight (N : ℕ) (p : Record × Item) : Prop :=
  let L := exactDelta p.2 N/(N:ℝ); let q := exactQ p.2 N
  (E N (Ioc (-L) (1-L))-completedEnergy N q)/((3/4:ℝ)*N) ≤
    (revise p).toBudget.energy-14/100

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cutoff_min : pairs.all (fun p => decide ((1/16:ℚ) ≤ p.1.cutoff)) = true :=
  by decide +kernel

theorem allowance_loss (b : Budget) {e delta reduction : ℝ} (he : e≤b.energy-reduction)
    (hH : 0≤b.cutoff) (hU : 0≤b.unsplittable) (hX : delta≤b.cutoff*reduction) :
    b.analyticLoss e + delta ≤ b.charge := by
  have q := mul_le_mul_of_nonneg_left he hH
  unfold Budget.analyticLoss Budget.charge
  nlinarith only [q,hU,hX]

private theorem overlay_degree (r : Record) : (overlay r).degree = r.degree := by
  unfold overlay
  split <;> rfl

private theorem overlay_budget (r : Record) :
    (overlay r).toBudget = {r.toBudget with dyadic := (overlay r).toBudget.dyadic} := by
  unfold overlay
  split <;> rfl

set_option maxHeartbeats 4000000 in
theorem frozen_from_budget_allowance
    (h : printedGRH → ∀ N c, baseN < N → Even N → slab N∈Finset.Icc 71 139 →
      ∀ hc : admissibleCell N c, let k := archiveIndex c hc.1
        angularWithAllowance N (pairAt k) ∧ energyTight N (pairAt k) ∧ directionClaim N k) :
    frozen := by
  apply frozen_from_actual_odd_integral
  intro hG N hN hEven hSlab
  let c := index N
  have hc : admissibleCell N c := index_spec N hN hSlab
  let k := archiveIndex c hc.1
  let p := pairAt k
  let r := revise p
  have hC : (manuscriptTable[k.val]!).cell=c := (archiveIndex_spec c hc.1).1
  have hp : p ∈ pairs := pairAt_mem k
  have hp1 : p.1∈manuscriptTable := (List.of_mem_zip hp).1
  have hp2 : p.2∈certifiedItems := (List.of_mem_zip hp).2
  have hP := (congrArg Record.cell (pairAt_match k)).trans hC
  have hSl : p.1.cell.L=slab N := (congrArg Cell.L hP).trans hc.2.1
  have hn : p.1.cell.lo≤N := (congrArg Cell.lo hP).trans_le hc.2.2.1
  obtain ⟨_,_,hlo,hhi⟩ := pairAt_keys hc
  have hr : entry table c = overlay r := by rw [← hC,overlay_at]
  obtain ⟨hd,hD,hCut,hU,hB⟩ := checked_spec overlay_checked hc.1
  rw [hr,overlay_degree] at hd hD
  rw [hr,overlay_budget] at hCut
  have hH0 : 0≤r.toBudget.cutoff := hCut
  have hH1 : r.toBudget.cutoff≤1 := by
    have hh := of_decide_eq_true ((List.all_eq_true.mp clipping_checked) _ hp)
    change ((p.1.cutoff:ℚ):ℝ)≤1
    exact_mod_cast hh
  have hsl4 : 4≤slab N := (by decide : 4≤71).trans (Finset.mem_Icc.mp hSlab).1
  have hsl : slab N≤139 := (Finset.mem_Icc.mp hSlab).2
  obtain ⟨hq0,hq1,hq2⟩ := exactQ_bounds p.2 hp2 hlo hhi
  obtain ⟨hL,hLu,hL10,hSep⟩ := exact_radius_scales p.2 hp2 hlo hhi
  have hqcap : (exactQ p.2 N:ℝ) ≤ p.2.2.1.Q := by exact_mod_cast hq2
  have hGeom : 8*(exactDelta p.2 N/(N:ℝ))*(exactQ p.2 N:ℝ)^2 < 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqcap 2)
      (by positivity : 0≤8*(exactDelta p.2 N/(N:ℝ)))).trans_lt hSep
  have hModel := weighted_energy_tail hsl4 hL (hL10.trans (by norm_num)) hGeom
  obtain ⟨hA,hE,hDir⟩ := h hG N c hN hEven hSlab hc
  have hM := exact_minor_charge hG hN hsl hc hDir hH0 hD
  have hRemain : remainingWithAllowance N p (overlay r).toBudget.dyadic
      (completedEnergy N (exactQ p.2 N)) (4/1000) (14/100) :=
    ⟨hA,hE,hM⟩
  obtain ⟨e,he,hJ⟩ := charges_bound_with_allowance hN hEven hp1 hp2 hSl hn hlo hhi hsl4 hD
    hH0 hH1 hG hModel hRemain
  let R := entry table c
  have hE' : e≤R.toBudget.energy-14/100 := by
    change e≤(entry table c).toBudget.energy-14/100
    rw [hr,overlay_budget]
    exact he
  have hC' : 0≤R.toBudget.cutoff := by
    change 0≤(entry table c).toBudget.cutoff
    rw [hr,overlay_budget]
    exact hH0
  have hI : 1-(R.toBudget.analyticLoss e+4/1000)≤
      (∫ t in (0:ℝ)..1, f N r.degree t).re/(2*E2 N) := by
    change 1-((entry table c).toBudget.analyticLoss e+4/1000)≤_ 
    rw [hr,overlay_budget]
    exact hJ
  have hCoef : (1/16:ℝ)≤R.toBudget.cutoff := by
    change (1/16:ℝ)≤(entry table c).toBudget.cutoff
    rw [hr,overlay_budget]
    change (1/16:ℝ)≤(p.1.cutoff:ℝ)
    have hh : (1/16:ℚ)≤p.1.cutoff := of_decide_eq_true (List.all_eq_true.mp cutoff_min _ hp)
    have hn := (Rat.cast_le (K:=ℝ)).mpr hh
    norm_num at hn ⊢
    exact hn
  have hAllow : (4/1000:ℝ) ≤ R.toBudget.cutoff*(14/100) := by
    nlinarith only [hCoef]
  have hLoss := allowance_loss R.toBudget hE' hC' hU hAllow
  have hC99 : ((99/100:ℚ):ℝ) < (6749/6750:ℝ) := by norm_num
  refine ⟨r.degree,hd,hD,?_⟩
  have hh := show (1/6750:ℝ) < (∫ t in (0:ℝ)..1, f N r.degree t).re/(2*E2 N) by
    linarith only [hC99,hB,hI,hLoss]
  simpa only [f,weight,mul_assoc] using hh

#print axioms frozen_from_budget_allowance
end GBLinnikOverlayAllowance
