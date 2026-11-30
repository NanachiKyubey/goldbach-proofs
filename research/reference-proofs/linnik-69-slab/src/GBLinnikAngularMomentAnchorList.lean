import GBLinnikAngularMomentWeightMultiples
import GBLinnikAngularMomentAnchorEval
open Finset
namespace GBLinnikAngularMomentHistogram

def weightsList (qs : Finset ℕ) (Q M : ℕ) (ds : List ℕ) : List (ℕ × ℤ) :=
  ds.map fun m => (m,weightMultiple qs Q M m)

def numericTerm (A j : ℕ) (e : ℕ × ℤ) : ℤ :=
  if e.2=0 then 0 else e.2*(if j=2 then code2 A e.1 else code4 A e.1)

def numericMoment (A j : ℕ) (W : List (ℕ × ℤ)) : ℤ :=
  (W.map (numericTerm A j)).sum

theorem numericMoment_append (A j : ℕ) (x y : List (ℕ × ℤ)) :
    numericMoment A j (x++y) = numericMoment A j x+numericMoment A j y := by
  unfold numericMoment
  rw [List.map_append,List.sum_append]

theorem weightsList_append (qs : Finset ℕ) (Q M : ℕ) (x y : List ℕ) :
    weightsList qs Q M (x++y) = weightsList qs Q M x++weightsList qs Q M y := by
  unfold weightsList
  rw [List.map_append]

theorem numericMoment_eq (qs : Finset ℕ) (Q M A j : ℕ)
    (hqs : ∀ q ∈ qs, 0<q ∧ q≤Q) :
    numericMoment A j (weightsList qs Q M (List.range (Q+1))) =
      anchorNatEval qs Q M A j := by
  unfold numericMoment weightsList anchorNatEval
  rw [List.map_map,←List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  congr 1
  apply List.map_congr_left
  intro m hm
  dsimp only [Function.comp_apply]
  unfold numericTerm
  dsimp only
  rw [weightMultiple_eq _ _ _ _ hqs]
  split_ifs <;> simp_all

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.numericMoment_eq
