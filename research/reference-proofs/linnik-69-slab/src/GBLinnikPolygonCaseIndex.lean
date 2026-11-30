import GBLinnikPolygonCase
namespace GBLinnikPolygon.Batch
open GBLinnikTable GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikSlabs

lemma tableLength : manuscriptTable.length = 104 := by decide +kernel

theorem record_index (c : Cell) (hc : c ∈ valid) :
    ∃ i : Fin 104, (manuscriptTable[i.val]!).cell = c ∧
      manuscriptTable[i.val]! = entry manuscriptTable c := by
  have hp := manuscriptTable_checked c hc
  cases hs : lookup manuscriptTable c with
  | none => simp [hs] at hp
  | some r =>
    have hfind : manuscriptTable.find? (fun t => decide (t.cell = c)) = some r := hs
    have hm : r ∈ manuscriptTable := List.mem_of_find?_eq_some hfind
    have hcell : r.cell = c := by
      have h := List.find?_some hfind
      simpa using h
    have he : r = entry manuscriptTable c := by simp [entry,hs]
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
    let j : Fin 104 := ⟨i.val, tableLength ▸ i.isLt⟩
    have hval : manuscriptTable[j.val]! = r := by
      simpa [j,List.get_eq_getElem] using hi
    exact ⟨j,hval ▸ hcell,hval.trans he⟩

end GBLinnikPolygon.Batch
#print axioms GBLinnikPolygon.Batch.record_index

open MeasureTheory Set
namespace GBLinnikPolygon.Batch
open GBLinnikTable GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikSlabs GBLinnikWeights
open GBLinnikMajorAnalyticCompactPrimePower

noncomputable def archiveIndex (c : Cell) (hc : c ∈ valid) : Fin 104 :=
  Classical.choose (record_index c hc)

theorem archiveIndex_spec (c : Cell) (hc : c ∈ valid) :
    (manuscriptTable[(archiveIndex c hc).val]!).cell = c ∧
      manuscriptTable[(archiveIndex c hc).val]! = entry manuscriptTable c :=
  Classical.choose_spec (record_index c hc)

/-- Select the exact polygon certificate for the actual analytic cell.
Its only analytic inputs are the physical spectrum bound and directional probabilities
on the shifted minor set. -/
theorem indexed_odd_minor
    (full : ∀ i : Fin 104, CertifiedCase i) (N : ℕ) (c : Cell)
    (hc : admissibleCell N c) (hL : 4 ≤ slab N)
    (L : ℝ) (M : Set ℝ) (hM : MeasurableSet M) (K : ℚ) (hK : 0 ≤ K)
    (hsup : ∀ t ∈ Ioc (-L) (1-L) \ M,
      ‖oddPrime N t‖^2 ≤ (K:ℝ)*((full (archiveIndex c hc.1)).S₂:ℝ))
    (hdir : let b := full (archiveIndex c hc.1)
      ∀ j < b.layers.size, ∀ q : Fin 28,
        (volume ((Ioc (-L) (1-L) \ M) ∩ directionBad N b.layers[j]! q)).toReal ≤
        (b.eps[j]!:ℝ) * probabilityWeight q) :
    -(((entry manuscriptTable c).cutoff : ℝ) *
      ∫ t in Ioc (-L) (1-L) \ M, OddPeriod.A (oddPrime N) N t) -
      (K:ℝ) * ((entry manuscriptTable c).exceptionalMinor : ℝ) ≤
      ∫ t in Ioc (-L) (1-L) \ M,
        (GBLinnikOddCirclePeriod.f N (entry manuscriptTable c).degree t).re := by
  have h := (full (archiveIndex c hc.1)).odd_minor N hL L M hM K hK hsup hdir
  simpa only [(archiveIndex_spec c hc.1).2] using h

end GBLinnikPolygon.Batch
#print axioms GBLinnikPolygon.Batch.indexed_odd_minor
