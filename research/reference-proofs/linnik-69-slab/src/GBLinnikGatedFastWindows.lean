import GBLinnikGatedFast

namespace GBLinnikGatedFast
theorem Fast.backward_append (N R d K s : ℕ) (xs ys : List (List ℕ)) (f : Fast) :
    Fast.backward N R d K s (xs++ys) f =
      Fast.backward N R d K s xs (Fast.backward N R d K (s+xs.length) ys f) := by
  induction xs generalizing s with
  | nil => simp [Fast.backward]
  | cons x xs ih =>
    simp only [List.cons_append,Fast.backward,List.length_cons]
    rw [ih,show s+1+xs.length = s+(xs.length+1) by omega]

#print axioms Fast.backward_append
end GBLinnikGatedFast
