import GBLinnikPolygonCasePadded
open MeasureTheory Set
namespace GBLinnikPolygon.Batch
open GBLinnikTable GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikSlabs GBLinnikPaperInterface
open GBLinnikMajorAnalyticCompactPrimePower GBLinnikRevisedBudget GBLinnikDyadicPaddedCaps

/-- Variable high-slab geometry: the period and major set are those actually
selected at N. The caller supplies the spectrum estimate on their complement,
not an estimate proved on a different, fixed comparison geometry. -/
theorem indexed_padded_odd_minor_at
    (full : ∀ i : Fin 104, CertifiedCase i)
    (hCoeff : ∀ i : Fin 104, (full i).S₂ = archiveS2[i.val]!)
    {N : ℕ} (hN : baseN < N) (c : Cell) (hc : admissibleCell N c)
    (Q : ℕ) (L : ℝ) (M : Set ℝ) (hM : MeasurableSet M)
    (hMmaj : LinnikMajorIndex.major Q L ⊆ M)
    (hsup : ∀ t ∈ Ioc (-L) (1-L), t ∉ LinnikMajorIndex.major Q L →
        ‖oddPrime N t‖^2/(2*E2 N) ≤
          ((8000/7576 : ℚ)^2 * archiveS2[(archiveIndex c hc.1).val]! : ℚ))
    (hdir : let b := full (archiveIndex c hc.1)
      ∀ j < b.layers.size, ∀ q : Fin 28,
        (volume ((Ioc (-L) (1-L) \ M) ∩ directionBad N b.layers[j]! q)).toReal ≤
        (b.eps[j]!:ℝ)*probabilityWeight q) :
    let P := Ioc (-L) (1-L) \ M;
    let r := entry revisedPadded c;
    -((r.cutoff : ℝ) * ∫ t in P, OddPeriod.A (oddPrime N) N t) -
      2*E2 N*(r.exceptionalMinor:ℝ) ≤ ∫ t in P, (GBLinnikOddCirclePeriod.f N r.degree t).re := by
  let i := archiveIndex c hc.1
  let b := full i
  let K : ℚ := (3*(N:ℚ)/4)*(8000/7576)^2
  have hK : 0 ≤ K := by unfold K; positivity
  have hl : 4 ≤ slab N := (by decide : 4 ≤ 71).trans (minSlab hN)
  have hE := twoE2_eq hN
  have hEp : 0 < 2*E2 N := by
    rw [hE]
    have hn : 0 < N := Nat.zero_lt_of_lt hN
    positivity
  have hKs : (K:ℝ) = 2*E2 N * ((8000/7576 : ℚ)^2 : ℚ) := by rw [hE]; unfold K; push_cast; ring
  have hSup : ∀ t ∈ Ioc (-L) (1-L) \ M, ‖oddPrime N t‖^2 ≤ (K:ℝ)*(b.S₂:ℝ) := by
    intro t ht
    have h := (div_le_iff₀ hEp).mp (hsup t ht.1 (fun hmem => ht.2 (hMmaj hmem)))
    have hb : b.S₂ = archiveS2[i.val]! := hCoeff i
    rw [hKs,hb]
    push_cast at h ⊢
    exact h.trans_eq (by ring)
  have h := b.odd_minor N hl L M hM K hK hSup hdir
  have hi : (manuscriptTable[i.val]!).cell = c := (archiveIndex_spec c hc.1).1
  have hv := padded_minor_fields i
  simp only [hi] at hv
  obtain ⟨hcut,hdeg,hex⟩ := hv
  have hp := pairAt_match i
  unfold revise at hcut hdeg hex
  simp only [hp] at hcut hdeg hex
  change -(((entry revisedPadded c).cutoff : ℝ) *
    ∫ t in Ioc (-L) (1-L) \ M, OddPeriod.A (oddPrime N) N t) -
      2*E2 N*((entry revisedPadded c).exceptionalMinor:ℝ) ≤
    ∫ t in Ioc (-L) (1-L) \ M, (GBLinnikOddCirclePeriod.f N (entry revisedPadded c).degree t).re
  rw [hcut,hdeg,hex]
  rw [hKs] at h
  have hscale : (0.80/0.7576:ℚ) = 8000/7576 := by norm_num
  simpa only [hscale,Rat.cast_mul,mul_assoc] using h

end GBLinnikPolygon.Batch
#print axioms GBLinnikPolygon.Batch.indexed_padded_odd_minor_at
