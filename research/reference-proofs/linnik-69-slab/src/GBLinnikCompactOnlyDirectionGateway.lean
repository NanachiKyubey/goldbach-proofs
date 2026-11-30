import GBLinnikExactQ31FinalLink
import GBLinnikAngularExactRetainedRecipeAll
import GBLinnikAngularMomentQ31TrueAnchorsCombined
import GBLinnikAngularMomentAnchorCaps

open Finset
noncomputable section
namespace GBLinnikCompactOnlyDirectionGateway
open GBLinnikExactQ31FinalLink GBLinnikAngularMomentHistogram GBLinnikAngularExactRetained
open GBLinnikTableArithmetic GBLinnikSlabs GBLinnikFrozenAssembly GBLinnikPaperInterface
open GBLinnikPolygon.Batch GBLinnikTableInterface GBLinnikDirectionReflectionGate
open GBLinnikSlackSixGateway GBLinnikOverlaySlackSix GBLinnikOuterActual GBLinnikStrictBudget
open GBLinnikMajorAnalyticCompactGeometryPull GBLinnikTable

def anchorValidFor (K : ℕ) : Prop :=
  let e := anchorRowAt K
  anchorMomentR (momentSet31 e.center) e.center 0 ≤ (e.bound0:ℝ) ∧
  anchorMomentR (momentSet31 e.center) e.center 2 ≤ (e.bound2:ℝ) ∧
  anchorMomentR (momentSet31 e.center) e.center 4 ≤ (e.bound4:ℝ)

set_option maxHeartbeats 3000000 in
theorem frozen_from_anchor_and_representatives
    (hmom : ∀ i : Fin 104, anchorValidFor (manuscriptTable[i.val]!).cell.L)
    (hmin : printedGRH → ∀ N c, baseN<N → Even N → slab N ∈ Finset.Icc 71 139 →
      ∀ hc : admissibleCell N c, representativeClaim N (archiveIndex c hc.1)) : frozen := by
  apply frozen_from_slack_six_and_representatives
  intro hG N c hN hEven hSl hc
  let k := archiveIndex c hc.1
  have hB : (10:ℕ)^20 ≤ N := (by decide : 10^20≤baseN).trans hN.le
  have hK : slab N=(manuscriptTable[k.val]!).cell.L :=
    hc.2.1.symm.trans (congrArg Cell.L (archiveIndex_spec c hc.1).1).symm
  have hC := scale_has_bound hN hK
  have h := full_anchor_allowance k hB hC (actual_trig_recipe_all k hB hC) (hmom k)
  refine ⟨?_,hmin hG N c hN hEven hSl hc⟩
  have hm := pairAt_match k
  unfold exceptionalSlackSix spare
  change exceptionalAngular N (pairAt k).1.cell.L (pairAt k).1.degree
    (cutFor (pairAt k).1.cell.L) ≤ ((pairAt k).1.exceptionalMajor:ℝ)
      + (((pairAt k).1.cutoff:ℝ)*(14/100)+6/1000)
  rw [hm,exceptional_angular_eq]
  have he : cutFor (manuscriptTable[k.val]!).cell.L = cutoffFor (manuscriptTable[k.val]!).cell.L := rfl
  rw [he]
  apply h.trans_eq
  ring

set_option maxHeartbeats 3000000 in
theorem frozen_from_representatives
    (hmin : printedGRH → ∀ N c, baseN<N → Even N → slab N ∈ Finset.Icc 71 139 →
      ∀ hc : admissibleCell N c, representativeClaim N (archiveIndex c hc.1)) : frozen := by
  apply frozen_from_anchor_and_representatives _ hmin
  intro i
  exact all_q31_anchors _ (q31_anchor_numeric_mem i)

#print axioms frozen_from_representatives
end GBLinnikCompactOnlyDirectionGateway
