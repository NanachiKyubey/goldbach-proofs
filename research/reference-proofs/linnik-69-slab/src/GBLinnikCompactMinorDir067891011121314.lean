import GBLinnikCompactMinorDir07891011121314
import GBLinnikDir6Complete

open Finset Set MeasureTheory
noncomputable section
namespace GBLinnikCompactMinorDir067891011121314
open GBLinnikCompactMinorCheckedSet
open GBLinnikDirectionReflectionGate
open GBLinnikTable GBLinnikTableInterface GBLinnikTableArithmetic
open GBLinnikPaperInterface GBLinnikFrozenAssembly GBLinnikPolygon.Batch

theorem dir6_checked {N : ℕ} {c : Cell} (hc : admissibleCell N c) :
    repCell N (archiveIndex c hc.1) 6 := by
  intro j hj
  have he : embed (6:Fin 15) = GBLinnikDir6.direction := Fin.ext rfl
  rw [he]
  exact GBLinnikDir6.actual_q6 hc j hj

theorem checked :
    setChecked (insert 6 (insert 0 (insert 13 (insert 11 (insert 10 (insert 12
      (insert 14 (insert 9 (insert 8 ({7} : Finset (Fin 15))))))))))) := by
  apply add_checked GBLinnikCompactMinorDir07891011121314.checked
  intro hG N c hN hEven hS hc
  exact dir6_checked hc

theorem frozen_from_other_representatives
    (h : setOpen (insert 6 (insert 0 (insert 13 (insert 11 (insert 10 (insert 12
      (insert 14 (insert 9 (insert 8 ({7} : Finset (Fin 15)))))))))))) : frozen :=
  close_set _ checked h

#print axioms GBLinnikCompactMinorDir067891011121314.frozen_from_other_representatives
end GBLinnikCompactMinorDir067891011121314
