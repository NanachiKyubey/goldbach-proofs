import GBLinnikCompactMinorDir789101214
import GBLinnikShortGateFreeDir11
import GBLinnikPureDir11OctClassifier

open Set MeasureTheory Finset
noncomputable section
namespace GBLinnikCompactMinorDir78910111214
open GBLinnikCompactMinorCheckedSet GBLinnikCompactMinorDir789101214
open GBLinnikDirectionReflectionGate GBLinnikRootPolygonBridge GBLinnikActualGuardTransport
open GBLinnikOverlayFinalGateway GBLinnikDyadicOverlayGate
open GBLinnikTable GBLinnikTableInterface GBLinnikTableArithmetic GBLinnikSlabs
open GBLinnikPaperInterface GBLinnikFrozenAssembly GBLinnikPolygon.Batch
open GBLinnikMajorAnalyticCompactRowsCharge
open GBLinnikMajorAnalyticCompactGeometryPull (measurable_major)

theorem dir11_checked {N : ℕ} {c : Cell} (hc : admissibleCell N c)
    (hS : slab N≤139) : repCell N (archiveIndex c hc.1) 11 := by
  let a := archiveIndex c hc.1
  let p := pairAt a
  let L := exactDelta p.2 N/(N:ℝ)
  let M := excluded N p
  have hq : embed (11:Fin 15) = GBLinnikShortDirection.d11 := Fin.ext rfl
  intro j hj
  rw [hq]
  by_cases hLo : slab N≤85
  · exact GBLinnikShortDirection.actual11_classifier N c hc hLo j hj L M
  · have hM : MeasurableSet M := (measurable_major _ _).union (cellOmitted_meas _ _)
    exact GBLinnikPureDir7.Wide11Oct.actual11_classifier N c hc (by omega) j hj L M hM

theorem set78910111214_checked :
    setChecked (insert 11 (insert 10 (insert 12 (insert 14 (insert 9 (insert 8 ({7} : Finset (Fin 15)))))))) := by
  apply add_checked set789101214_checked
  intro hG N c hN hEven hS hc
  exact dir11_checked hc (Finset.mem_Icc.mp hS).2

theorem frozen_from_other_representatives
    (h : setOpen (insert 11 (insert 10 (insert 12 (insert 14 (insert 9 (insert 8 ({7} : Finset (Fin 15))))))))) : frozen :=
  close_set _ set78910111214_checked h

#print axioms GBLinnikCompactMinorDir78910111214.frozen_from_other_representatives
end GBLinnikCompactMinorDir78910111214
