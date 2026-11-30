import GBLinnikMinorRationalOddFrozen
import GBLinnikRevisedBudget
import GBLinnikMajorAnalyticCompactGeometryFull

open Real MeasureTheory Set Finset
noncomputable section
namespace GBLinnikMinorRationalCaps
open GBLinnikMajorAnalyticCompactRowsCharge GBLinnikMajorAnalyticCompactEndpointCaps
open GBLinnikMajorAnalyticCompletedZeros
open GBLinnikSlabs GBLinnikPaperInterface GBLinnikMinorFullSpectrum
open GBLinnikMajorAnalyticCompactPrimePower GBLinnikCircle

def exactSafeRow (r : Row) (i : Item) : Row :=
  let v := {r with q := lowerQ i, D := (⌊i.2.2.1.deltaLo⌋ : ℤ).toNat}
  {v with amp := v.ampBound}

def exactRows := rows.zip certifiedItems

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem exactRows_checked :
    exactRows.all (fun p => decide ((exactSafeRow p.1 p.2).good)) = true := by decide +kernel

theorem good_safeRow (p : Row × Item) (hp : p ∈ exactRows) : (exactSafeRow p.1 p.2).good :=
  of_decide_eq_true ((List.all_eq_true.mp exactRows_checked) _ hp)

#print axioms exactRows_checked
end GBLinnikMinorRationalCaps
