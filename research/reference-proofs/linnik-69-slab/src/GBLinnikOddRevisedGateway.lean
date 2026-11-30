import GBLinnikOddCirclePeriod
import GBLinnikRevisedBudget
import GBLinnikMajorAnalyticCompactOddFrozen

open Finset MeasureTheory Set
noncomputable section
namespace GBLinnikOddRevisedGateway
open GBLinnikRevisedBudget GBLinnikTableSlack GBLinnikTableArithmetic
open GBLinnikTableInterface GBLinnikTable GBLinnikStrictBudget
open GBLinnikFrozenAssembly GBLinnikSlabs GBLinnikPaperInterface
open GBLinnikOddCirclePeriod GBLinnikMajorAnalyticCompactOddFrozen

set_option maxHeartbeats 2000000 in
/-- Exact final gateway with the true odd-prime spectrum and the revised
104-cell rational budget. The sole analytic input uses the true weighted
energy difference before applying its cell-specific numerical cap. -/
theorem frozen_from_true_odd_analysis
    (hAnalysis : printedGRH → ∀ N c, baseN < N → Even N →
      slab N ∈ Finset.Icc 71 139 → admissibleCell N c →
      let r := entry revisedTable c
      ∃ e : ℝ, e ≤ r.toBudget.energy ∧
        1-r.toBudget.analyticLoss e ≤
          (∫ t in (0:ℝ)..1, f N r.degree t).re / (2*E2 N)) : frozen := by
  apply frozen_from_actual_odd_integral
  intro hG N hn hEven hSlab
  let c := index N
  let r := entry revisedTable c
  have hs : admissibleCell N c := index_spec N hn hSlab
  obtain ⟨hd,hD,hC,hU,hB⟩ := checked_spec revised_checked hs.1
  obtain ⟨e,hE,hI⟩ := hAnalysis hG N c hn hEven hSlab hs
  have hLoss := r.toBudget.loss_le_charge hC hU hE
  have hC99 : ((99/100:ℚ):ℝ) < (6749/6750:ℝ) := by norm_num
  refine ⟨r.degree,hd,hD,?_⟩
  have h := show (1/6750:ℝ) < (∫ t in (0:ℝ)..1, f N r.degree t).re/(2*E2 N) by
    linarith only [hC99,hB,hI,hLoss]
  simpa only [f,weight,mul_assoc] using h

#print axioms frozen_from_true_odd_analysis
end GBLinnikOddRevisedGateway
