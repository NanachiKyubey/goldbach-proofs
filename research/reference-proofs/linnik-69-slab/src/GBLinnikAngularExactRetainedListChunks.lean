import GBLinnikAngularExactRetainedList
open Finset
namespace GBLinnikAngularExactRetained
open GBLinnikAngularFiniteRadii GBLinnikAngularSharedGrid GBLinnikAngularRotationFixed

theorem pairRange_join (tab : Array (ℤ×ℤ)) (K d q : ℕ) (L : List (ℕ×ℕ))
    (lo u v : ℕ) :
    pairRange tab K d q L lo u + pairRange tab K d q L (lo+u) v =
      pairRange tab K d q L lo (u+v) := by
  unfold pairRange
  rw [←List.range'_append_1 (s:=lo) (m:=u) (n:=v),List.map_append,List.sum_append]

theorem pairRange_extend (tab : Array (ℤ×ℤ)) (K d q : ℕ) (L : List (ℕ×ℕ))
    {lo u v A B : ℕ}
    (hA : pairRange tab K d q L lo u=A) (hB : pairRange tab K d q L (lo+u) v=B) :
    pairRange tab K d q L lo (u+v)=A+B := by
  rw [←hA,←hB,pairRange_join]

end GBLinnikAngularExactRetained
