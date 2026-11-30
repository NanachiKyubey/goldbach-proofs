import GBLinnikCompactOnlyDirectionGateway
import GBLinnikActualGuardTransport

open Set MeasureTheory Finset
noncomputable section
namespace GBLinnikCompactMinorCheckedSet
open GBLinnikCompactOnlyDirectionGateway GBLinnikDirectionReflectionGate
open GBLinnikTable GBLinnikTableInterface GBLinnikTableArithmetic GBLinnikSlabs
open GBLinnikPaperInterface GBLinnikFrozenAssembly GBLinnikPolygon.Batch
open GBLinnikRootPolygonBridge GBLinnikActualGuardTransport

def repCell (N : ℕ) (k : Fin 104) (q : Fin 15) : Prop :=
  let b := certifiedAt k
  ∀ j < b.layers.size,
    (volume (domain N (pairAt k) ∩ directionBad N b.layers[j]! (embed q))).toReal ≤
      (b.eps[j]!:ℝ)*probabilityWeight (embed q)

theorem rep_of_split {N : ℕ} {k : Fin 104} (s : Finset (Fin 15))
    (h : ∀ q ∈ s, repCell N k q)
    (h' : ∀ q ∉ s, repCell N k q) : representativeClaim N k := by
  intro j hj q
  by_cases hq : q∈s
  · exact h q hq j hj
  · exact h' q hq j hj

def setChecked (s : Finset (Fin 15)) : Prop :=
  printedGRH → ∀ N c, baseN<N → Even N → slab N ∈ Finset.Icc 71 139 →
    ∀ hc : admissibleCell N c, ∀ q ∈ s, repCell N (archiveIndex c hc.1) q

def setOpen (s : Finset (Fin 15)) : Prop :=
  printedGRH → ∀ N c, baseN<N → Even N → slab N ∈ Finset.Icc 71 139 →
    ∀ hc : admissibleCell N c, ∀ q ∉ s, repCell N (archiveIndex c hc.1) q

theorem close_set (s : Finset (Fin 15)) (hs : setChecked s) (h' : setOpen s) : frozen := by
  apply frozen_from_representatives
  intro hG N c hN hEven hSlab hc
  exact rep_of_split s (hs hG N c hN hEven hSlab hc) (h' hG N c hN hEven hSlab hc)

theorem add_checked {s : Finset (Fin 15)} (hs : setChecked s) {q : Fin 15}
    (hq : printedGRH → ∀ N c, baseN<N → Even N → slab N ∈ Finset.Icc 71 139 →
      ∀ hc : admissibleCell N c, repCell N (archiveIndex c hc.1) q) :
    setChecked (insert q s) := by
  intro hG N c hN hEven hSlab hc r hr
  obtain rfl | h := Finset.mem_insert.mp hr
  · exact hq hG N c hN hEven hSlab hc
  · exact hs hG N c hN hEven hSlab hc r h

#print axioms close_set
end GBLinnikCompactMinorCheckedSet
