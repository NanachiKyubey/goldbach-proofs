import GBLinnikMajorAnalyticCompactAngularBudget
import GBLinnikMajorAnalyticCompactMersenneData
import GBLinnikMajorAnalyticCompactPrimorialCert
open Finset Nat LinnikMajorIndex
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikMajorAnalyticCompactEndpointCaps GBLinnikMajorAnalyticCompactRowsCharge
open GBLinnikTableArithmetic GBLinnikRevisedBudget GBLinnikSlabs GBLinnikOuterActual

theorem outside_budget_certified (p : Record × Item) (hp : p∈GBLinnikRevisedBudget.pairs) {N : ℕ}
    (hN : p.2.2.1.lo≤N) (hHi : N ≤ p.2.2.1.hi) (hK : p.1.cell.L=slab N)
    (hExc : exceptionalAngular N p.1.cell.L p.1.degree (cutFor p.1.cell.L) ≤ (p.1.exceptionalMajor:ℝ))
 :
    let q := exactQ p.2 N
    let L := exactDelta p.2 N/(N:ℝ)
    outsideCharge N p.1.degree q L (major q L) (major 1 L) ≤
      ((3/4:ℝ)*N)*((p.1.exceptionalMajor:ℝ)+(p.1.remainingMajor:ℝ)) :=
  outside_budget_from_exc_and_caps p hp hN hHi hK hExc
    (fun i hi hs => lagItem_one i hi hs primeProduct2048_eq)

end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.outside_budget_certified
