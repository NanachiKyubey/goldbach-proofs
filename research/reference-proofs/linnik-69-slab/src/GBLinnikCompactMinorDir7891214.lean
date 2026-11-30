import GBLinnikCompactMinorDir78914
import GBLinnikShortGateFreeDir12
import GBLinnikPureDir12WideClassifier

open Set MeasureTheory Finset
noncomputable section
namespace GBLinnikCompactMinorDir7891214
open GBLinnikCompactMinorCheckedSet GBLinnikCompactMinorDir78914
open GBLinnikDirectionReflectionGate GBLinnikRootPolygonBridge GBLinnikActualGuardTransport
open GBLinnikOverlayFinalGateway GBLinnikDyadicOverlayGate
open GBLinnikTable GBLinnikTableInterface GBLinnikTableArithmetic GBLinnikSlabs
open GBLinnikPaperInterface GBLinnikFrozenAssembly GBLinnikPolygon.Batch
open GBLinnikMajorAnalyticCompactRowsCharge
open GBLinnikMajorAnalyticCompactGeometryPull (measurable_major)

theorem dir12_checked {N : ℕ} {c : Cell} (hc : admissibleCell N c)
    (hS : slab N≤139) : repCell N (archiveIndex c hc.1) 12 := by
  let a := archiveIndex c hc.1
  let p := pairAt a
  let L := exactDelta p.2 N/(N:ℝ)
  let M := excluded N p
  have hq : embed (12:Fin 15) = GBLinnikShortDirection.d12 := Fin.ext rfl
  intro j hj
  rw [hq]
  by_cases hLo : slab N≤85
  · exact GBLinnikShortDirection.actual12_classifier N c hc hLo j hj L M
  · have hM : MeasurableSet M := (measurable_major _ _).union (cellOmitted_meas _ _)
    exact GBLinnikPureDir7.Wide12.actual12_classifier N c hc (by omega) j hj L M hM

theorem set7891214_checked :
    setChecked (insert 12 (insert 14 (insert 9 (insert 8 ({7} : Finset (Fin 15)))))) := by
  apply add_checked set78914_checked
  intro hG N c hN hEven hS hc
  exact dir12_checked hc (Finset.mem_Icc.mp hS).2

theorem frozen_from_other_representatives
    (h : setOpen (insert 12 (insert 14 (insert 9 (insert 8 ({7} : Finset (Fin 15))))))) : frozen :=
  close_set _ set7891214_checked h

#print axioms GBLinnikCompactMinorDir7891214.frozen_from_other_representatives
end GBLinnikCompactMinorDir7891214
