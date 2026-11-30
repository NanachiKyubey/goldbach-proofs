import GBLinnikShortQ1Core
import GBLinnikShortGateFreeCommon
import GBLinnikRootPolygonBridge


namespace GBLinnikShortQ1Core
open Set MeasureTheory Finset GBLinnikShortDirection GBLinnikTable GBLinnikTableInterface
open GBLinnikTableArithmetic GBLinnikSlabs GBLinnikPolygon.Batch
open GBLinnikActualGuardTransport GBLinnikDyadicPaddedCaps GBLinnikDyadicFinalCharge
open GBLinnikMajorAnalyticCompactEndpointCaps GBLinnikMajorAnalyticCompactRowsCharge GBLinnikOuterActual GBLinnikRootPolygonBridge

def archCap (i : Fin 40) : Cap := GBLinnikDyadicPaddedCaps.rows[i.val]'(by
  have h : GBLinnikDyadicPaddedCaps.rows.length=40 := by decide
  rw [h]; exact i.isLt)
def padBits (L : ℕ) : ℕ := if L<76 then 35 else 40
def padCount (L : ℕ) : ℕ := if L<76 then 38 else 37

theorem archCap_match (i : Fin 40) :
    lookupCap (pairAt (shortIndex i)).1.cell = some (archCap i) ∧ (archCap i).L=shortL i := by
  rw [pairAt_match]
  fin_cases i <;> exact ⟨rfl,rfl⟩

theorem padBits_exact (L : ℕ) : bits L = padBits L := rfl
theorem padCount_ok (L : ℕ) : padCount L < count L := by
  unfold padCount count
  split <;> simp_all

def selected (L : ℕ) (q : Fin 4) : Prop :=
  L≤75 ∨ q.val<2 ∨ (q.val=2 ∧ L≤78)
instance (L : ℕ) (q : Fin 4) : Decidable (selected L q) := by unfold selected; infer_instance

theorem actual_classifier (N : ℕ) (c : Cell) (hc : admissibleCell N c) (hK : slab N≤85)
    (momentCap : ℕ → Fin 4 → ℕ)
    (cover : ∀ i : Fin 40, ∀ j : Fin 24, ∃ q : Fin 4,
      ScalarOK (certifiedAt (shortIndex i)) (shortL i) j.val q (momentCap (shortL i) q) ∧ selected (shortL i) q)
    (bound : ∀ {z : Record×Item} {v : Cap} (i : Fin 104) (j : ℕ) (q : Fin 4),
      71≤slab N → slab N≤85 → lookupCap z.1.cell=some v → v.L=slab N →
      0≤exactDelta z.2 N/(N:ℝ) → exactDelta z.2 N/(N:ℝ)≤1 →
      selected (slab N) q → ScalarOK (certifiedAt i) (slab N) j q (momentCap (slab N) q) →
      (volume (domain N z ∩ directionBad N (certifiedAt i).layers[j]! dir)).toReal ≤
        ((certifiedAt i).eps[j]!:ℝ)*probabilityWeight dir)
    (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) :
    let a := archiveIndex c hc.1
    (volume (domain N (pairAt a) ∩ directionBad N (certifiedAt a).layers[j]! dir)).toReal ≤
      ((certifiedAt a).eps[j]!:ℝ)*probabilityWeight dir := by
  let a := archiveIndex c hc.1
  have hL : (manuscriptTable[a.val]!).cell.L = slab N :=
    (congrArg Cell.L (archiveIndex_spec c hc.1).1).trans hc.2.1
  have ha : a.val < 40 := (short_archive_class a).mp (by rw [hL]; exact hK)
  let i : Fin 40 := ⟨a.val,ha⟩
  have hi : shortIndex i = a := Fin.ext rfl
  have hN : slab N = shortL i := by unfold shortL; rw [hi]; exact hL.symm
  have hj' : j < (certifiedAt (shortIndex i)).layers.size := by rw [hi]; exact hj
  obtain ⟨q,hq,hsel⟩ := cover i ⟨j,(shortGeometry i).2.2 ▸ hj'⟩
  change ScalarOK (certifiedAt (shortIndex i)) (shortL i) j q (momentCap (shortL i) q) at hq
  rw [hi,←hN] at hq
  rw [←hN] at hsel
  obtain ⟨hcap,hv⟩ := archCap_match i
  rw [hi] at hcap
  rw [←hN] at hv
  obtain ⟨_,_,hlo,hhi⟩ := pairAt_keys hc
  have hIt := (List.of_mem_zip (pairAt_mem a)).2
  obtain ⟨hLo,_,hHi,_⟩ := exact_radius_scales (pairAt a).2 hIt hlo hhi
  exact bound a j q (hN.symm ▸ (shortGeometry i).1) hK hcap hv hLo (hHi.trans (by norm_num)) hsel hq

end GBLinnikShortQ1Core
