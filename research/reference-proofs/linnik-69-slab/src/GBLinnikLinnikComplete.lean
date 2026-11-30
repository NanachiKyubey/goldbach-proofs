import GBLinnikCompactMinorExcept5
import GBLinnikHighQ5All
import GBLinnikShortQ5All

open Finset Set MeasureTheory
noncomputable section
namespace GBLinnikLinnikComplete
open GBLinnikCompactMinorCheckedSet
open GBLinnikDirectionReflectionGate
open GBLinnikTable GBLinnikTableInterface GBLinnikTableArithmetic
open GBLinnikSlabs
open GBLinnikPaperInterface GBLinnikFrozenAssembly GBLinnikPolygon.Batch

theorem dir5_checked {N : ℕ} {c : Cell} (hc : admissibleCell N c) :
    repCell N (archiveIndex c hc.1) 5 := by
  intro j hj
  by_cases h : slab N ≤ 85
  · exact GBLinnikShortQ5.actual_short hc h j hj
  · exact GBLinnikHighQ5.actual_high hc (by omega) j hj

private theorem only5 :
    ∀ q : Fin 15, q ∉
      (insert 3 (insert 4 (insert 1 (insert 2 (insert 6 (insert 0 (insert 13 (insert 11 (insert 10 (insert 12 (insert 14 (insert 9 (insert 8 ({7} : Finset (Fin 15))))))))))))))) →
      q = 5 := by decide

theorem exact_frozen : GBLinnikFrozenAssembly.frozen := by
  apply GBLinnikCompactMinorExcept5.frozen_from_other_representatives
  intro hG N c hN hEven hSlab hc q hq
  obtain rfl := only5 q hq
  exact dir5_checked hc

#print axioms exact_frozen
end GBLinnikLinnikComplete
