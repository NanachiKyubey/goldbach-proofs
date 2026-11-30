import GBLinnikDyadicOverlayGate
import GBLinnikOuterPaddedGateway
import GBLinnikPolygonCasesMap

open MeasureTheory Set Finset
noncomputable section
namespace GBLinnikOverlayFinalGateway
open GBLinnikPolygon.Batch GBLinnikRootPolygonBridge GBLinnikDyadicOverlayGate
open GBLinnikMinorDyadicMerge GBLinnikOuterActual GBLinnikOuterCharges
open GBLinnikOddCirclePeriod GBLinnikWeightedModelEnergy
open GBLinnikDyadicPaddedOverlay GBLinnikDyadicPaddedCaps
open GBLinnikMajorAnalyticCompactOddFrozen
open GBLinnikRevisedBudget GBLinnikTableSlack GBLinnikTableArithmetic
open GBLinnikTableInterface GBLinnikTable GBLinnikStrictBudget
open GBLinnikFrozenAssembly GBLinnikSlabs GBLinnikPaperInterface
open GBLinnikMajorAnalyticCompactRowsCharge GBLinnikMajorAnalyticCompactEndpointCaps
open GBLinnikMajorAnalyticCompletedZeros
open LinnikMajorIndex (major)
open GBLinnikMajorAnalyticCompactGeometryPull (measurable_major)

def excluded (N : ℕ) (p : Record × Item) : Set ℝ :=
  major (exactQ p.2 N) (exactDelta p.2 N/(N:ℝ)) ∪ cellOmitted N p

def angularClaim (N : ℕ) (p : Record × Item) : Prop :=
  let r := revise p; let L := exactDelta p.2 N/(N:ℝ); let q := exactQ p.2 N
  outsideCharge N r.degree q L (major q L) (major 1 L) ≤
    (r.toBudget.exceptionalMajor+r.toBudget.remainingMajor)*((3/4:ℝ)*N)

def energyClaim (N : ℕ) (p : Record × Item) : Prop :=
  let L := exactDelta p.2 N/(N:ℝ); let q := exactQ p.2 N
  (E N (Ioc (-L) (1-L))-completedEnergy N q)/((3/4:ℝ)*N) ≤ (revise p).toBudget.energy

def directionClaim (N : ℕ) (k : Fin 104) : Prop :=
  let b := certifiedAt k; let p := pairAt k; let L := exactDelta p.2 N/(N:ℝ)
  ∀ j < b.layers.size, ∀ q : Fin 28,
    (volume ((Ioc (-L) (1-L) \ excluded N p) ∩ directionBad N b.layers[j]! q)).toReal ≤
        (b.eps[j]!:ℝ)*probabilityWeight q

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem overlay_at (i : Fin 104) :
    entry table (manuscriptTable[i.val]!).cell = overlay (revise (pairAt i)) := by
  have h : ∀ j : Fin 104, entry table (manuscriptTable[j.val]!).cell = overlay (revise (pairAt j)) :=
    by decide +kernel
  exact h i

private theorem overlay_degree (r : Record) : (overlay r).degree = r.degree := by
  unfold overlay
  split <;> rfl

private theorem overlay_budget (r : Record) :
    (overlay r).toBudget = {r.toBudget with dyadic := (overlay r).toBudget.dyadic} := by
  unfold overlay
  split <;> rfl

private theorem adjust_fields (r : Record) :
    (adjust r).cutoff = r.cutoff ∧ (adjust r).exceptionalMinor =r.exceptionalMinor ∧
      (adjust r).degree=r.degree := by
  unfold adjust
  split <;> exact ⟨rfl,rfl,rfl⟩

set_option maxHeartbeats 3000000 in
theorem exact_minor_charge {N : ℕ} (hG : rightNonvanishing) (hN : baseN<N)
    (hsl : slab N≤139) {c : Cell} (hc : admissibleCell N c)
    (hdir : directionClaim N (archiveIndex c hc.1)) (hH : 0≤(revise (pairAt (archiveIndex c hc.1))).toBudget.cutoff)
    (hd : (revise (pairAt (archiveIndex c hc.1))).degree≤10) :
    let p := pairAt (archiveIndex c hc.1); let L := exactDelta p.2 N/(N:ℝ);
    let q := exactQ p.2 N; let r := revise p; let P := Ioc (-L) (1-L);
    -r.toBudget.cutoff*E N (P \ major q L) -
       (r.toBudget.exceptionalMinor+(overlay r).toBudget.dyadic)*((3/4:ℝ)*N)
      ≤ J N r.degree (P \ major q L) := by
  intro p L q r P
  let k := archiveIndex c hc.1
  let B := major q L
  let D := cellOmitted N p
  have hS : D⊆P\B := cellOmitted_sub N p
  have hD : MeasurableSet D := cellOmitted_meas N p
  have hM : MeasurableSet (excluded N p) := (measurable_major _ _).union hD
  have hx : B⊆excluded N p := subset_union_left
  have hxI : P\excluded N p = (P\B)\D := by
    unfold excluded
    ext x
    simp only [mem_sdiff,mem_union]
    tauto
  obtain ⟨_,_,hlo,hhi⟩ := pairAt_keys hc
  have hD0 := omitted_budget hN hG p (pairAt_mem k) hlo hhi hd
  have h := indexed_true_minor certifiedAt certifiedAt_scalar hG hN hsl hc _ hM hx hdir
  have he : 2*E2 N = ((3/4:ℝ)*N) := by
    rw [twoE2_eq hN]
    ring
  have hC : (manuscriptTable[k.val]!).cell=c := (archiveIndex_spec c hc.1).1
  obtain ⟨hcut,hdeg,hex⟩ := padded_minor_fields k
  rw [hC] at hcut hdeg hex
  change _ ≤ ∫ t in P\excluded N p, (f N (entry revisedPadded c).degree t).re at h
  rw [hcut,hdeg,hex,he,hxI] at h
  have hm : -r.toBudget.cutoff*E N ((P\B)\D) -
      r.toBudget.exceptionalMinor*((3/4:ℝ)*N) ≤ J N r.degree ((P\B)\D) := by
    change -((r.cutoff:ℝ)*(∫ t in (P\B)\D, GBLinnikPolygon.OddPeriod.A
      (GBLinnikMajorAnalyticCompactPrimePower.oddPrime N) N t)) -
        ((3/4:ℝ)*N)*(r.exceptionalMinor:ℝ) ≤
        ∫ t in (P\B)\D, (f N r.degree t).re at h
    unfold E J G
    unfold GBLinnikPolygon.OddPeriod.A at h
    have he' : (∫ t in (P\B)\D, ‖GBLinnikMajorAnalyticCompactPrimePower.oddPrime N t‖^2*
      ‖GBLinnikCircle.shiftSpectrum (slab N) t‖^2) =
      (∫ t in (P\B)\D, ‖GBLinnikCircle.shiftSpectrum (slab N) t‖^2*
      ‖GBLinnikMajorAnalyticCompactPrimePower.oddPrime N t‖^2) := by simp_rw [mul_comm]
    rw [he'] at h
    rw [neg_mul]
    rw [mul_comm _ ((3/4:ℝ)*N)]
    exact h
  have hD1 : -((overlay r).toBudget.dyadic*((3/4:ℝ)*N)) ≤ J N r.degree D := by
    simpa only [neg_mul] using hD0
  have hm1 := minor_with_dyadic hH hD hS hm hD1
  rwa [add_mul]

set_option maxHeartbeats 4000000 in
theorem frozen_from_three_claims
    (h : printedGRH → ∀ N c, baseN < N → Even N → slab N∈Finset.Icc 71 139 →
      ∀ hc : admissibleCell N c, let k := archiveIndex c hc.1
        angularClaim N (pairAt k) ∧ energyClaim N (pairAt k) ∧ directionClaim N k) :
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
  have hRemain : remainingWithModel N p (overlay r).toBudget.dyadic (completedEnergy N (exactQ p.2 N)) :=
    ⟨hA,hE,hM⟩
  obtain ⟨e,he,hJ⟩ := charges_bound_with_model hN hEven hp1 hp2 hSl hn hlo hhi hsl4 hD
    hH0 hH1 hG hModel hRemain
  let R := entry table c
  have hE' : e≤R.toBudget.energy := by
    change e≤(entry table c).toBudget.energy
    rw [hr,overlay_budget]
    exact he
  have hC' : 0≤R.toBudget.cutoff := by
    change 0≤(entry table c).toBudget.cutoff
    rw [hr,overlay_budget]
    exact hH0
  have hI : 1-R.toBudget.analyticLoss e≤
      (∫ t in (0:ℝ)..1, f N r.degree t).re/(2*E2 N) := by
    change 1-(entry table c).toBudget.analyticLoss e≤_ 
    rw [hr,overlay_budget]
    exact hJ
  have hLoss := R.toBudget.loss_le_charge hC' hU hE'
  have hC99 : ((99/100:ℚ):ℝ) < (6749/6750:ℝ) := by norm_num
  refine ⟨r.degree,hd,hD,?_⟩
  have hh := show (1/6750:ℝ) < (∫ t in (0:ℝ)..1, f N r.degree t).re/(2*E2 N) by
    linarith only [hC99,hB,hI,hLoss]
  simpa only [f,weight,mul_assoc] using hh

#print axioms exact_minor_charge
#print axioms frozen_from_three_claims
end GBLinnikOverlayFinalGateway
