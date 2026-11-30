import GBLinnikDir6ShortClassifier
import GBLinnikDir6ShortScalarFastLink
open Set MeasureTheory
namespace GBLinnikDir6ShortCore
open GBLinnikSlabs GBLinnikPolygon.Batch GBLinnikShortDirection
open GBLinnikGateFree GBLinnikActualGuardTransport GBLinnikDyadicPaddedCaps GBLinnikDyadicFinalCharge
open GBLinnikTable GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikTransfer
open GBLinnikMajorAnalyticCompactEndpointCaps GBLinnikMajorAnalyticCompactRowsCharge GBLinnikRootPolygonBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem actual_classifier_used_fast (N : ℕ) (c : Cell) (hc : admissibleCell N c) (hK : slab N≤85)
    (momentCap : ℕ → Fin 4 → ℕ)
    (cover : ∀ i : Fin 40, ∀ j : Fin 24, ∃ q : Fin 4,
      FastScalarOK (certifiedAt (shortIndex i)) (shortL i) j.val q (momentCap (shortL i) q) ∧ 0<momentCap (shortL i) q)
    (bound : ∀ {z : Record×Item} {v : Cap} (i : Fin 104) (j : ℕ) (q : Fin 4),
      71≤slab N → slab N≤85 → lookupCap z.1.cell=some v → v.L=slab N →
      0≤exactDelta z.2 N/(N:ℝ) → exactDelta z.2 N/(N:ℝ)≤1 →
      FastScalarOK (certifiedAt i) (slab N) j q (momentCap (slab N) q) → 0<momentCap (slab N) q →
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
  obtain ⟨q,hq,hUsed⟩ := cover i ⟨j,(shortGeometry i).2.2 ▸ hj'⟩
  change FastScalarOK (certifiedAt (shortIndex i)) (shortL i) j q (momentCap (shortL i) q) at hq
  rw [hi,←hN] at hq
  obtain ⟨hcap,hv⟩ := archCap_match i
  rw [hi] at hcap
  rw [←hN] at hv
  obtain ⟨_,_,hlo,hhi⟩ := pairAt_keys hc
  have hIt := (List.of_mem_zip (pairAt_mem a)).2
  obtain ⟨hLo,_,hHi,_⟩ := exact_radius_scales (pairAt a).2 hIt hlo hhi
  exact bound a j q (hN.symm ▸ (shortGeometry i).1) hK hcap hv hLo (hHi.trans (by norm_num)) hq (hN.symm ▸ hUsed)

end GBLinnikDir6ShortCore
