import GBLinnikCompactMinorExcept35
import GBLinnikHighQ3All
import GBLinnikShortQ3All

open Finset Set MeasureTheory
noncomputable section
namespace GBLinnikCompactMinorExcept5
open GBLinnikCompactMinorCheckedSet
open GBLinnikDirectionReflectionGate
open GBLinnikTable GBLinnikTableInterface GBLinnikTableArithmetic
open GBLinnikSlabs
open GBLinnikPaperInterface GBLinnikFrozenAssembly GBLinnikPolygon.Batch

theorem dir3_checked {N : ℕ} {c : Cell} (hc : admissibleCell N c) :
    repCell N (archiveIndex c hc.1) 3 := by
  intro j hj
  by_cases h : slab N ≤ 85
  · exact GBLinnikShortQ3.actual_short hc h j hj
  · exact GBLinnikHighQ3.actual_high hc (by omega) j hj

theorem checked :
    setChecked (insert 3 (insert 4 (insert 1 (insert 2 (insert 6 (insert 0 (insert 13 (insert 11 (insert 10 (insert 12 (insert 14 (insert 9 (insert 8 ({7} : Finset (Fin 15))))))))))))))) := by
  apply add_checked GBLinnikCompactMinorExcept35.checked
  intro hG N c hN hEven hS hc
  exact dir3_checked hc

theorem frozen_from_other_representatives
    (h : setOpen (insert 3 (insert 4 (insert 1 (insert 2 (insert 6 (insert 0 (insert 13 (insert 11 (insert 10 (insert 12 (insert 14 (insert 9 (insert 8 ({7} : Finset (Fin 15)))))))))))))))) : frozen :=
  close_set _ checked h

#print axioms GBLinnikCompactMinorExcept5.frozen_from_other_representatives
end GBLinnikCompactMinorExcept5
