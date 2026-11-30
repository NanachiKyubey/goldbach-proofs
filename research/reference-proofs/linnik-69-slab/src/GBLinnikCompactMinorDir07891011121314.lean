import GBLinnikCompactMinorDir7891011121314
import GBLinnikAxisHighClassifier
import GBLinnikShortQ0All

open Set MeasureTheory Finset
noncomputable section
namespace GBLinnikCompactMinorDir07891011121314
open GBLinnikCompactMinorCheckedSet GBLinnikCompactMinorDir78910111214
open GBLinnikDirectionReflectionGate GBLinnikActualGuardTransport
open GBLinnikOverlayFinalGateway GBLinnikDyadicOverlayGate
open GBLinnikTable GBLinnikTableInterface GBLinnikTableArithmetic GBLinnikSlabs
open GBLinnikPaperInterface GBLinnikFrozenAssembly GBLinnikPolygon.Batch
open GBLinnikMajorAnalyticCompactRowsCharge
open GBLinnikMajorAnalyticCompactGeometryPull (measurable_major)

theorem dir0_checked {N : ℕ} {c : Cell} (hc : admissibleCell N c) :
    repCell N (archiveIndex c hc.1) 0 := by
  let a := archiveIndex c hc.1
  let p := pairAt a
  let L := exactDelta p.2 N/(N:ℝ)
  let M := excluded N p
  intro j hj
  have hLo : (manuscriptTable[a.val]!).cell.L=slab N :=
    (congrArg Cell.L (archiveIndex_spec c hc.1).1).trans hc.2.1
  by_cases hh : 86≤slab N
  · exact GBLinnikAxisHighArchive.classifier N c hc hh j hj L M
  · have hi : a.val<40 := by
      by_contra h
      have ht := (GBLinnikAxisHighArchive.high_range a).mpr (by omega)
      exact hh (hLo ▸ ht)
    exact GBLinnikShortQ0All.actual_short hc hi j hj

theorem checked : setChecked (insert 0 (insert 13 (insert 11 (insert 10 (insert 12 (insert 14 (insert 9 (insert 8 ({7} : Finset (Fin 15)))))))))) := by
  apply add_checked GBLinnikCompactMinorDir7891011121314.checked
  intro hG N c hN hEven hS hc
  exact dir0_checked hc
theorem frozen_from_other_representatives
    (h : setOpen (insert 0 (insert 13 (insert 11 (insert 10 (insert 12 (insert 14 (insert 9 (insert 8 ({7} : Finset (Fin 15))))))))))) : frozen := close_set _ checked h
#print axioms GBLinnikCompactMinorDir07891011121314.frozen_from_other_representatives
end GBLinnikCompactMinorDir07891011121314
