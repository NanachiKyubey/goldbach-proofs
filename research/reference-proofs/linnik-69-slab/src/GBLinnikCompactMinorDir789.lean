import GBLinnikCompactMinorDir78
import GBLinnikShortGateFreeDir9
import GBLinnikPureDir9WideClassifier
import GBLinnikCompactMinorCheckedSet
import GBLinnikShortGateFreeDir7
import GBLinnikShortGateFreeDir8
import GBLinnikPureDir7WideClassifier
import GBLinnikPureDir8WideClassifier

open Set MeasureTheory Finset
noncomputable section
namespace GBLinnikCompactMinorDir789
open GBLinnikCompactMinorCheckedSet GBLinnikCompactMinorDir78
open GBLinnikDirectionReflectionGate GBLinnikRootPolygonBridge GBLinnikActualGuardTransport
open GBLinnikOverlayFinalGateway GBLinnikDyadicOverlayGate
open GBLinnikTable GBLinnikTableInterface GBLinnikTableArithmetic GBLinnikSlabs
open GBLinnikPaperInterface GBLinnikFrozenAssembly GBLinnikPolygon.Batch
open GBLinnikMajorAnalyticCompactRowsCharge
open GBLinnikMajorAnalyticCompactGeometryPull (measurable_major)

theorem dir9_checked {N : ℕ} {c : Cell} (hc : admissibleCell N c)
    (hS : slab N≤139) : repCell N (archiveIndex c hc.1) 9 := by
  let a := archiveIndex c hc.1
  let p := pairAt a
  let L := exactDelta p.2 N/(N:ℝ)
  let M := excluded N p
  have hq : embed (9:Fin 15) = GBLinnikShortDirection.d9 := Fin.ext rfl
  intro j hj
  rw [hq]
  by_cases hLo : slab N≤85
  · exact GBLinnikShortDirection.actual9_classifier N c hc hLo j hj L M
  · have hM : MeasurableSet M := (measurable_major _ _).union (cellOmitted_meas _ _)
    exact GBLinnikPureDir7.Wide9.actual9_classifier N c hc (by omega) j hj L M hM

theorem set789_checked : setChecked (insert 9 (insert 8 ({7} : Finset (Fin 15)))) := by
  apply add_checked set78_checked
  intro hG N c hN hEven hS hc
  exact dir9_checked hc (Finset.mem_Icc.mp hS).2

theorem frozen_from_other_representatives
    (h : setOpen (insert 9 (insert 8 ({7} : Finset (Fin 15))))) : frozen :=
  close_set _ set789_checked h

#print axioms GBLinnikCompactMinorDir789.frozen_from_other_representatives
end GBLinnikCompactMinorDir789
