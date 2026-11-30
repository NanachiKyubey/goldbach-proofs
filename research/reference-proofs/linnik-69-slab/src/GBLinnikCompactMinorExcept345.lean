import GBLinnikCompactMinorExcept1345
import GBLinnikActualHighShortQ1

open Finset Set MeasureTheory
noncomputable section
namespace GBLinnikCompactMinorExcept345
open GBLinnikCompactMinorCheckedSet
open GBLinnikDirectionReflectionGate
open GBLinnikTable GBLinnikTableInterface GBLinnikTableArithmetic
open GBLinnikPaperInterface GBLinnikFrozenAssembly GBLinnikPolygon.Batch

theorem dir1_checked {N : ℕ} {c : Cell} (hc : admissibleCell N c) :
    repCell N (archiveIndex c hc.1) 1 := by
  intro j hj
  exact GBLinnikActualHighShortQ1.actual hc j hj

theorem checked :
    setChecked (insert 1 (insert 2 (insert 6 (insert 0 (insert 13 (insert 11 (insert 10 (insert 12 (insert 14 (insert 9 (insert 8 ({7} : Finset (Fin 15))))))))))))) := by
  apply add_checked GBLinnikCompactMinorExcept1345.checked
  intro hG N c hN hEven hS hc
  exact dir1_checked hc

theorem frozen_from_other_representatives
    (h : setOpen (insert 1 (insert 2 (insert 6 (insert 0 (insert 13 (insert 11 (insert 10 (insert 12 (insert 14 (insert 9 (insert 8 ({7} : Finset (Fin 15)))))))))))))) : frozen :=
  close_set _ checked h

#print axioms GBLinnikCompactMinorExcept345.frozen_from_other_representatives
end GBLinnikCompactMinorExcept345
