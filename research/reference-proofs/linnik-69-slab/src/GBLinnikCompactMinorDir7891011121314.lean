import GBLinnikCompactMinorDir78910111214
import GBLinnikDir13Classifier

open Set MeasureTheory Finset
noncomputable section
namespace GBLinnikCompactMinorDir7891011121314
open GBLinnikCompactMinorCheckedSet GBLinnikCompactMinorDir78910111214
open GBLinnikDirectionReflectionGate GBLinnikActualGuardTransport
open GBLinnikOverlayFinalGateway GBLinnikDyadicOverlayGate
open GBLinnikTable GBLinnikTableInterface GBLinnikTableArithmetic GBLinnikSlabs
open GBLinnikPaperInterface GBLinnikFrozenAssembly GBLinnikPolygon.Batch
open GBLinnikMajorAnalyticCompactRowsCharge
open GBLinnikMajorAnalyticCompactGeometryPull (measurable_major)

theorem dir13_checked {N : ℕ} {c : Cell} (hc : admissibleCell N c) :
    repCell N (archiveIndex c hc.1) 13 := by
  let a := archiveIndex c hc.1
  let p := pairAt a
  let L := exactDelta p.2 N/(N:ℝ)
  let M := excluded N p
  have hq : embed (13:Fin 15) = GBLinnikDir13.d13 := Fin.ext rfl
  intro j hj
  rw [hq]
  have hM : MeasurableSet M := (measurable_major _ _).union (cellOmitted_meas _ _)
  exact GBLinnikDir13.Archive.classifier N c hc j hj L M hM

theorem checked : setChecked (insert 13 (insert 11 (insert 10 (insert 12 (insert 14 (insert 9 (insert 8 ({7} : Finset (Fin 15))))))))) := by
  apply add_checked set78910111214_checked
  intro hG N c hN hEven hS hc
  exact dir13_checked hc
theorem frozen_from_other_representatives
    (h : setOpen (insert 13 (insert 11 (insert 10 (insert 12 (insert 14 (insert 9 (insert 8 ({7} : Finset (Fin 15)))))))))) : frozen := close_set _ checked h
#print axioms GBLinnikCompactMinorDir7891011121314.frozen_from_other_representatives
end GBLinnikCompactMinorDir7891011121314
