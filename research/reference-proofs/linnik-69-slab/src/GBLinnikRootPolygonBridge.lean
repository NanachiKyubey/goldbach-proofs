import GBLinnikMinorRationalActual
import GBLinnikPolygonCasePaddedVariable

open MeasureTheory Set Finset
noncomputable section
namespace GBLinnikRootPolygonBridge
open GBLinnikPolygon.Batch GBLinnikSlabs GBLinnikPaperInterface
open GBLinnikTable GBLinnikTableArithmetic GBLinnikTableSlack GBLinnikTableInterface
open GBLinnikRevisedBudget GBLinnikDyadicPaddedCaps
open GBLinnikMinorRationalCaps GBLinnikMajorAnalyticCompactPrimePower
open GBLinnikMajorAnalyticCompactEndpointCaps GBLinnikMajorAnalyticCompactRowsCharge
open GBLinnikMajorAnalyticCompletedZeros
open LinnikMajorIndex (major)

theorem pairAt_mem (i : Fin 104) : pairAt i ∈ pairs := List.getElem_mem ..

theorem safePair_mem (i : Fin 104) : (rowAt i,(pairAt i).2) ∈ exactRows := by
  have hP : pairs[i.val]? = some (pairAt i) :=
    List.getElem?_eq_getElem (pairsLength.symm ▸ i.isLt)
  unfold pairs at hP
  have hQ := (List.getElem?_zip_eq_some.mp hP).2
  have hR : GBLinnikMinorRationalCaps.rows[i.val]? = some (rowAt i) :=
    List.getElem?_eq_getElem (rowsLength.symm ▸ i.isLt)
  exact List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hR,hQ⟩)

theorem pairAt_keys {N : ℕ} {c : Cell} (hc : admissibleCell N c) :
    let i := archiveIndex c hc.1
    (rowAt i).lo≤N ∧ N≤(rowAt i).hi ∧ (pairAt i).2.2.1.lo≤N ∧ N≤(pairAt i).2.2.1.hi := by
  intro i
  have hC : (manuscriptTable[i.val]!).cell = c := (archiveIndex_spec c hc.1).1
  have hR := (rowAt_cell i).trans hC
  have hP := congrArg Record.cell (pairAt_match i)
  rw [hC] at hP
  have hA := of_decide_eq_true ((List.all_eq_true.mp aligned) _ (pairAt_mem i))
  unfold align at hA
  obtain ⟨_,hL,hH⟩ := hA
  rw [hP] at hL hH
  refine ⟨?_,?_,?_,?_⟩
  · exact (congrArg Cell.lo hR).trans_le hc.2.2.1
  · exact hc.2.2.2.le.trans_eq (congrArg Cell.hi hR).symm
  · exact hL.symm.trans_le hc.2.2.1
  · exact hc.2.2.2.le.trans_eq hH

theorem indexed_true_minor
    (full : ∀ i : Fin 104, CertifiedCase i)
    (hCoeff : ∀ i : Fin 104, (full i).S₂ = archiveS2[i.val]!)
    (hGRH : rightNonvanishing) {N : ℕ} (hN : baseN < N) (hsl : slab N≤139)
    {c : Cell} (hc : admissibleCell N c)
    (M : Set ℝ) (hM : MeasurableSet M)
    (hMmaj : let i := (pairAt (archiveIndex c hc.1)).2;
      major (exactQ i N) (exactDelta i N/(N:ℝ)) ⊆ M)
    (hdir : let k := archiveIndex c hc.1;
      let L := exactDelta (pairAt k).2 N/(N:ℝ);
      let b := full k;
      ∀ j < b.layers.size, ∀ q : Fin 28,
        (volume ((Ioc (-L) (1-L) \ M) ∩ directionBad N b.layers[j]! q)).toReal ≤
          (b.eps[j]!:ℝ)*probabilityWeight q) :
    let i := (pairAt (archiveIndex c hc.1)).2;
    let L := exactDelta i N/(N:ℝ);
    let P := Ioc (-L) (1-L) \ M;
    let r := entry revisedPadded c;
    -((r.cutoff : ℝ) * ∫ t in P, GBLinnikPolygon.OddPeriod.A (oddPrime N) N t) -
      2*E2 N*(r.exceptionalMinor:ℝ) ≤ ∫ t in P, (GBLinnikOddCirclePeriod.f N r.degree t).re := by
  let k := archiveIndex c hc.1
  let i := (pairAt k).2
  let L := exactDelta i N/(N:ℝ)
  obtain ⟨hlo,hhi,hblo,hbhi⟩ := pairAt_keys hc
  apply indexed_padded_odd_minor_at full hCoeff hN c hc (exactQ i N) L M hM hMmaj _ hdir
  intro t ht ht'
  have h := odd_prime_minor_exact_pair hGRH hN hsl (rowAt k,i) (safePair_mem k) hlo hhi hblo hbhi ht ht'
  apply h.trans
  exact_mod_cast mul_le_mul_of_nonneg_left (s2_align k) (sq_nonneg (8000/7576:ℚ))

#print axioms indexed_true_minor
end GBLinnikRootPolygonBridge
