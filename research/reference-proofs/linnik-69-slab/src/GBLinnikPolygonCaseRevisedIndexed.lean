import GBLinnikPolygonCaseIndex
import GBLinnikPolygonCaseS2
import GBLinnikPolygonCaseRevised
open MeasureTheory Set
namespace GBLinnikPolygon.Batch
open GBLinnikTable GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikSlabs GBLinnikPaperInterface
open GBLinnikMajorAnalyticCompactPrimePower GBLinnikMinorRationalCaps
open GBLinnikRevisedBudget GBLinnikMajorAnalyticCompletedZeros

/-- Index alignment feeds the already proved odd-prime S₂ bound and the revised
charge into the exact polygon consumer. Only the directional measures remain
as analytic premises beyond right nonvanishing. -/
theorem revised_indexed_odd_minor (i : Fin 104) (b : CertifiedCase i)
    (hCoeff : b.S₂ = archiveS2[i.val]!)
    (hGRH : rightNonvanishing) {N : ℕ} (hN : baseN < N) (hsl : slab N ≤ 139)
    (hc : admissibleCell N (manuscriptTable[i.val]!).cell)
    (M : Set ℝ) (hM : MeasurableSet M)
    (hMmaj : LinnikMajorIndex.major (rowAt i).q (((rowAt i).D:ℝ)/(N:ℝ)) ⊆ M)
    (p : Record × GBLinnikMajorAnalyticCompactEndpointCaps.Item)
    (hp : p.1 = manuscriptTable[i.val]!)
    (hdir : ∀ j < b.layers.size, ∀ q : Fin 28,
      (volume ((Ioc (-(((rowAt i).D:ℝ)/(N:ℝ))) (1-((rowAt i).D:ℝ)/(N:ℝ)) \ M) ∩
        directionBad N b.layers[j]! q)).toReal ≤ (b.eps[j]!:ℝ) * probabilityWeight q) :
    let P := Ioc (-(((rowAt i).D:ℝ)/(N:ℝ))) (1-((rowAt i).D:ℝ)/(N:ℝ)) \ M;
    -(((revise p).cutoff : ℝ) * ∫ t in P, OddPeriod.A (oddPrime N) N t) -
      2*E2 N * ((revise p).exceptionalMinor : ℝ) ≤
      ∫ t in P, (GBLinnikOddCirclePeriod.f N (revise p).degree t).re := by
  have hl : 4 ≤ slab N := (by decide : 4 ≤ 71).trans (minSlab hN)
  have hk := rowAt_cell i
  have hlo : (rowAt i).cell.lo ≤ N := (congrArg Cell.lo hk).symm ▸ hc.2.2.1
  have hhi : N ≤ (rowAt i).cell.hi := (congrArg Cell.hi hk).symm ▸ hc.2.2.2.le
  exact b.revised_minor hGRH hN hl hsl (rowAt_mem i) hlo hhi
    (hCoeff.symm ▸ s2_align i) M hM hMmaj p hp hdir
end GBLinnikPolygon.Batch
#print axioms GBLinnikPolygon.Batch.revised_indexed_odd_minor
