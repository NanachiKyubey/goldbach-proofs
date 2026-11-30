import GBLinnikPolygonCaseRevisedIndexed
import GBLinnikDyadicPaddedCaps
open MeasureTheory Set
namespace GBLinnikPolygon.Batch
open GBLinnikTable GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikSlabs GBLinnikPaperInterface
open GBLinnikMajorAnalyticCompactPrimePower GBLinnikMinorRationalCaps
open GBLinnikRevisedBudget GBLinnikMajorAnalyticCompletedZeros
open GBLinnikDyadicPaddedCaps GBLinnikMajorAnalyticCompactEndpointCaps

set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem pairsLength : pairs.length = 104 := by decide +kernel

def pairAt (i : Fin 104) : Record × Item := pairs[i.val]'(pairsLength.symm ▸ i.isLt)

theorem pairAt_match (i : Fin 104) : (pairAt i).1 = manuscriptTable[i.val]! := by
  have h : ∀ j : Fin 104, (pairAt j).1 = manuscriptTable[j.val]! := by decide +kernel
  exact h i

/-- The dyadic caps change only the dyadic component, not the minor-integral data. -/
theorem padded_minor_fields (i : Fin 104) :
    let r := entry revisedPadded (manuscriptTable[i.val]!).cell
    r.cutoff = (revise (pairAt i)).cutoff ∧ r.degree = (revise (pairAt i)).degree ∧
      r.exceptionalMinor = (revise (pairAt i)).exceptionalMinor := by
  have h : ∀ j : Fin 104,
      let r := entry revisedPadded (manuscriptTable[j.val]!).cell
      r.cutoff = (revise (pairAt j)).cutoff ∧ r.degree = (revise (pairAt j)).degree ∧
        r.exceptionalMinor = (revise (pairAt j)).exceptionalMinor := by decide +kernel
  exact h i

theorem indexed_padded_odd_minor
    (full : ∀ i : Fin 104, CertifiedCase i)
    (hCoeff : ∀ i : Fin 104, (full i).S₂ = archiveS2[i.val]!)
    (hGRH : rightNonvanishing) {N : ℕ} (hN : baseN < N) (hsl : slab N ≤ 139)
    (c : Cell) (hc : admissibleCell N c) (M : Set ℝ)
    (hM : MeasurableSet M)
    (hMmaj : let r := rowAt (archiveIndex c hc.1)
      LinnikMajorIndex.major r.q ((r.D:ℝ)/(N:ℝ)) ⊆ M)
    (hdir : let i := archiveIndex c hc.1
      let r := rowAt i
      let b := full i
      ∀ j < b.layers.size, ∀ q : Fin 28,
        (volume ((Ioc (-((r.D:ℝ)/(N:ℝ))) (1-(r.D:ℝ)/(N:ℝ)) \ M) ∩
          directionBad N b.layers[j]! q)).toReal ≤ (b.eps[j]!:ℝ)*probabilityWeight q) :
    let u := rowAt (archiveIndex c hc.1);
    let P := Ioc (-((u.D:ℝ)/(N:ℝ))) (1-(u.D:ℝ)/(N:ℝ)) \ M;
    let r := entry revisedPadded c;
    -((r.cutoff : ℝ) * ∫ t in P, OddPeriod.A (oddPrime N) N t) -
      2*E2 N*(r.exceptionalMinor:ℝ) ≤ ∫ t in P, (GBLinnikOddCirclePeriod.f N r.degree t).re := by
  let i := archiveIndex c hc.1
  have hi : (manuscriptTable[i.val]!).cell = c := (archiveIndex_spec c hc.1).1
  have hc' : admissibleCell N (manuscriptTable[i.val]!).cell := hi.symm ▸ hc
  have h := revised_indexed_odd_minor i (full i) (hCoeff i) hGRH hN hsl hc'
    M hM hMmaj (pairAt i) (pairAt_match i) hdir
  have hv := padded_minor_fields i
  simp only [hi] at hv
  obtain ⟨hcut,hdeg,hex⟩ := hv
  simpa only [hcut,hdeg,hex] using h

end GBLinnikPolygon.Batch
#print axioms GBLinnikPolygon.Batch.indexed_padded_odd_minor
