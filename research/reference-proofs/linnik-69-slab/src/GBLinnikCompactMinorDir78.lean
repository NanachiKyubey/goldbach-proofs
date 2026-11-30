import GBLinnikCompactMinorCheckedSet
import GBLinnikShortGateFreeDir7
import GBLinnikShortGateFreeDir8
import GBLinnikPureDir7WideClassifier
import GBLinnikPureDir8WideClassifier

open Set MeasureTheory Finset
noncomputable section
namespace GBLinnikCompactMinorDir78
open GBLinnikCompactMinorCheckedSet
open GBLinnikDirectionReflectionGate GBLinnikRootPolygonBridge GBLinnikActualGuardTransport
open GBLinnikOverlayFinalGateway GBLinnikDyadicOverlayGate
open GBLinnikTable GBLinnikTableInterface GBLinnikTableArithmetic GBLinnikSlabs
open GBLinnikPaperInterface GBLinnikFrozenAssembly GBLinnikPolygon.Batch
open GBLinnikMajorAnalyticCompactRowsCharge
open GBLinnikMajorAnalyticCompactGeometryPull (measurable_major)

theorem dir7_checked {N : ℕ} {c : Cell} (hc : admissibleCell N c)
    (hS : slab N≤139) : repCell N (archiveIndex c hc.1) 7 := by
  let a := archiveIndex c hc.1
  let p := pairAt a
  let L := exactDelta p.2 N/(N:ℝ)
  let M := excluded N p
  have hq : embed (7:Fin 15) = GBLinnikShortDirection.d7 := Fin.ext rfl
  intro j hj
  rw [hq]
  by_cases hLo : slab N≤85
  · exact GBLinnikShortDirection.actual7_classifier N c hc hLo j hj L M
  · have hM : MeasurableSet M := (measurable_major _ _).union (cellOmitted_meas _ _)
    exact GBLinnikPureDir7.Wide.actual7_classifier N c hc (by omega) j hj L M hM

theorem dir8_checked {N : ℕ} {c : Cell} (hc : admissibleCell N c)
    (hS : slab N≤139) : repCell N (archiveIndex c hc.1) 8 := by
  let a := archiveIndex c hc.1
  let p := pairAt a
  let L := exactDelta p.2 N/(N:ℝ)
  let M := excluded N p
  have hq : embed (8:Fin 15) = GBLinnikShortDirection.d8 := Fin.ext rfl
  intro j hj
  rw [hq]
  by_cases hLo : slab N≤85
  · exact GBLinnikShortDirection.actual8_classifier N c hc hLo j hj L M
  · have hM : MeasurableSet M := (measurable_major _ _).union (cellOmitted_meas _ _)
    exact GBLinnikPureDir7.Wide8.actual8_classifier N c hc (by omega) j hj L M hM

theorem set78_checked : setChecked (insert 8 ({7} : Finset (Fin 15))) := by
  apply add_checked
  · intro hG N c hN hEven hS hc q hq
    have he : q = 7 := Finset.mem_singleton.mp hq
    subst q
    exact dir7_checked hc (Finset.mem_Icc.mp hS).2
  · intro hG N c hN hEven hS hc
    exact dir8_checked hc (Finset.mem_Icc.mp hS).2

theorem frozen_from_other_representatives
    (h : setOpen (insert 8 ({7} : Finset (Fin 15)))) : frozen :=
  close_set _ set78_checked h

#print axioms frozen_from_other_representatives
end GBLinnikCompactMinorDir78
