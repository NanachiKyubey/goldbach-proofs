import GBLinnikAxisHighCheckAll
import GBLinnikAxisHighBounds0
import GBLinnikAxisHighBounds1
open Set MeasureTheory Finset
namespace GBLinnikAxisHighArchive
open GBLinnikAxisHigh GBLinnikHighAxisActual GBLinnikGateFree GBLinnikPolygon.Batch
open GBLinnikSlabs GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem actual_of_cell (N : ℕ) (i : Fin 64) (hK : slab N=entryK i)
    (j : Nat) (hj : j<nb i) (L : ℝ) (M : Set ℝ) :
    (volume ((Ioc (-L) (1-L) \ M) ∩ directionBad N (certifiedAt (idx i)).layers[j]! direction)).toReal ≤
      ((certifiedAt (idx i)).eps[j]!:ℝ)*probabilityWeight direction := by
  let t := tilt (row i j).1
  have hChk := check_all i ⟨j,hj⟩
  obtain ⟨hb,he,hs⟩ := hChk
  have hK4 : 4≤entryK i := by have hh := archive_range i; omega
  have ht : 0<t := by unfold t tilt; split <;> norm_num
  have hP := GBLinnikShortDirection.coeffs_eq_wfQ t (entryK i-4)
  rw [Nat.sub_add_cancel hK4] at hP
  refine high_probability _ L M hK4 hK ht he hP ?_ hs
  have hEq : 82+(k i).val=entryK i-4 := by
    have hh := archive_range i
    change 82+(entryK i-86)=entryK i-4
    omega
  rw [←hEq]
  have hVal : (row i j).1=0 ∨ (row i j).1=1 := by
    change (row i j).1<2 at hb
    omega
  change moment 1 0 (tilt (row i j).1) (82+(k i).val) ≤ (upper (row i j).1 (k i):ℝ)
  rcases hVal with h|h
  · rw [h]; exact bounds0 (k i)
  · rw [h]; exact bounds1 (k i)

set_option maxHeartbeats 0 in
theorem high_range : ∀ a : Fin 104,
    86≤(manuscriptTable[a.val]!).cell.L ↔ 40≤a.val := by
  decide +kernel

theorem classifier (N : ℕ) (c : Cell) (hc : admissibleCell N c) (hK : 86≤slab N)
    (j : Nat) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size)
    (L : ℝ) (M : Set ℝ) :
    let b := certifiedAt (archiveIndex c hc.1)
    (volume ((Ioc (-L) (1-L) \ M) ∩ directionBad N b.layers[j]! direction)).toReal ≤
      (b.eps[j]!:ℝ)*probabilityWeight direction := by
  let a := archiveIndex c hc.1
  have hL : (manuscriptTable[a.val]!).cell.L=slab N :=
    (congrArg Cell.L (archiveIndex_spec c hc.1).1).trans hc.2.1
  have ha : 40≤a.val := (high_range a).mp (by rw [hL]; exact hK)
  let i : Fin 64 := ⟨a.val-40,by have hh:=a.isLt; omega⟩
  have hi : idx i=a := by ext; change 40+(a.val-40)=a.val; omega
  have hN : slab N=entryK i := by unfold entryK; rw [hi]; exact hL.symm
  have hj' : j<nb i := by unfold nb; rw [hi]; exact hj
  have hh := actual_of_cell N i hN j hj' L M
  change (volume ((Ioc (-L) (1-L) \ M) ∩ directionBad N (certifiedAt a).layers[j]! direction)).toReal ≤
      ((certifiedAt a).eps[j]!:ℝ)*probabilityWeight direction
  rwa [hi] at hh

#print axioms classifier
end GBLinnikAxisHighArchive
