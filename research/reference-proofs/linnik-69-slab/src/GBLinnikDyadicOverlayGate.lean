import GBLinnikRootPolygonBridge
import GBLinnikDyadicPaddedOverlay
import GBLinnikDyadicShift

open MeasureTheory Set Finset
noncomputable section
namespace GBLinnikDyadicOverlayGate
open GBLinnikPolygon.Batch GBLinnikRootPolygonBridge GBLinnikOuterActual
open GBLinnikDyadicPaddedCaps GBLinnikDyadicPaddedOverlay GBLinnikDyadicShift
open GBLinnikDyadicParameters
open GBLinnikTableArithmetic GBLinnikSlabs GBLinnikPaperInterface GBLinnikRevisedBudget
open GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticCompactEndpointCaps GBLinnikMajorAnalyticCompactRowsCharge
open LinnikMajorIndex (major)
open GBLinnikDyadicFinalCharge

def cellOmitted (N : ℕ) (p : Record × Item) : Set ℝ :=
  match lookupCap p.1.cell with
  | none => ∅
  | some a => omitted (count a.L) (bits a.L) (exactQ p.2 N) (exactDelta p.2 N/(N:ℝ))

theorem cellOmitted_meas (N : ℕ) (p : Record × Item) : MeasurableSet (cellOmitted N p) := by
  unfold cellOmitted
  split
  · exact MeasurableSet.empty
  · exact omitted_meas _ _ _ _

theorem cellOmitted_sub (N : ℕ) (p : Record × Item) :
    let L := exactDelta p.2 N/(N:ℝ)
    cellOmitted N p⊆Ioc (-L) (1-L) \ major (exactQ p.2 N) L := by
  unfold cellOmitted
  dsimp only
  split
  · exact empty_subset _
  · exact omitted_subset _ _ _ _

def capMatches (p : Record × Item) : Prop :=
  match lookupCap p.1.cell with
  | none => 0≤(revise p).dyadic
  | some a => p.2.1<96 ∧ a.lo=p.2.2.1.lo ∧ a.hi=p.2.2.1.hi ∧ (a.delta:ℚ)≤p.2.2.1.delta

instance (p : Record × Item) : Decidable (capMatches p) := by
  unfold capMatches
  split <;> infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem all_match : pairs.all (fun p => decide (capMatches p)) = true := by decide +kernel

theorem omitted_budget {N : ℕ} (hN : baseN<N) (hG : rightNonvanishing)
    (p : Record × Item) (hp : p∈pairs) (hlo : p.2.2.1.lo≤N) (hhi : N≤p.2.2.1.hi)
    (hd : (revise p).degree≤10) :
    -(overlay (revise p)).toBudget.dyadic*((3/4:ℝ)*N) ≤
      J N (revise p).degree (cellOmitted N p) := by
  have ht : capMatches p := of_decide_eq_true (List.all_eq_true.mp all_match _ hp)
  have hi := (List.of_mem_zip hp).2
  have hgeo := exact_radius_scales p.2 hi hlo hhi
  have hQ := exactQ_bounds p.2 hi hlo hhi
  have hu : (revise p).cell=p.1.cell := rfl
  have hN4 : 4≤N := (by norm_num [baseN] : 4≤baseN).trans hN.le
  have hR : 0≤(3/4:ℝ)*N := by positivity
  cases hC : lookupCap p.1.cell with
  | none =>
    unfold capMatches at ht
    rw [hC] at ht
    have hT : 0≤((revise p).dyadic:ℝ) := by exact_mod_cast ht
    unfold cellOmitted overlay
    rw [hu,hC]
    change -((revise p).dyadic:ℝ)*((3/4:ℝ)*N) ≤ J N (revise p).degree (∅ : Set ℝ)
    simp only [J,Measure.restrict_empty,integral_zero_measure]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hT) hR
  | some a =>
    unfold capMatches at ht
    rw [hC] at ht
    obtain ⟨h96,hLo,hHi,hD⟩ := ht
    have ha : a∈GBLinnikDyadicPaddedCaps.rows := List.mem_of_find?_eq_some hC
    have hD' : (a.delta:ℝ)/N≤exactDelta p.2 N/(N:ℝ) := by
      rw [exactDelta,if_pos h96]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hD) (by positivity)
    unfold cellOmitted overlay
    rw [hu,hC]
    change -(((a.result+1/10000:ℚ):ℝ))*((3/4:ℝ)*N) ≤ _
    push_cast
    exact omitted_charge ha hN hN4 hd (hLo.trans_le hlo) (hhi.trans_eq hHi.symm)
      hG (by omega : 1≤exactQ p.2 N) hgeo.1 (hgeo.2.2.1.trans (by norm_num)) hD'

#print axioms all_match
#print axioms omitted_budget
end GBLinnikDyadicOverlayGate
