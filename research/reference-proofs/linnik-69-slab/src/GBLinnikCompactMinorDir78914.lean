import GBLinnikCompactMinorDir789
import GBLinnikDir14CompactClassifier

open Set MeasureTheory Finset
noncomputable section
namespace GBLinnikCompactMinorDir78914
open GBLinnikCompactMinorCheckedSet GBLinnikCompactMinorDir789
open GBLinnikDirectionReflectionGate GBLinnikActualGuardTransport
open GBLinnikOverlayFinalGateway GBLinnikDyadicOverlayGate
open GBLinnikTable GBLinnikTableInterface GBLinnikTableArithmetic GBLinnikSlabs
open GBLinnikPaperInterface GBLinnikFrozenAssembly GBLinnikPolygon.Batch
open GBLinnikMajorAnalyticCompactRowsCharge
open GBLinnikMajorAnalyticCompactGeometryPull (measurable_major)

theorem dir14_checked {N : ℕ} {c : Cell} (hc : admissibleCell N c) :
    repCell N (archiveIndex c hc.1) 14 := by
  let a := archiveIndex c hc.1
  let p := pairAt a
  let L := exactDelta p.2 N/(N:ℝ)
  let M := excluded N p
  have hq : embed (14:Fin 15) = GBLinnikDir14.Compact.d := Fin.ext rfl
  intro j hj
  rw [hq]
  have hM : MeasurableSet M := (measurable_major _ _).union (cellOmitted_meas _ _)
  exact GBLinnikDir14.Compact.classifier N c hc j hj L M hM

theorem set78914_checked : setChecked (insert 14 (insert 9 (insert 8 ({7} : Finset (Fin 15))))) := by
  apply add_checked set789_checked
  intro hG N c hN hEven hS hc
  exact dir14_checked hc

theorem frozen_from_other_representatives
    (h : setOpen (insert 14 (insert 9 (insert 8 ({7} : Finset (Fin 15)))))) : frozen :=
  close_set _ set78914_checked h

#print axioms GBLinnikCompactMinorDir78914.frozen_from_other_representatives
end GBLinnikCompactMinorDir78914
