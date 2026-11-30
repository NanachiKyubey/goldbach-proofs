import GBLinnikDir6RoundedRange
import GBLinnikDir6RoundedLink

namespace GBLinnikDir6
open GBLinnikGateFree

private theorem body_push (w u : List ℕ) (n : ℕ) :
    body w (roundedStep w u) n=body w u (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [body,ih]

private theorem body_add (w u : List ℕ) (n start : ℕ) :
    body w (body w u start) n = body w u (start+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change roundedStep w (body w (body w u start) n) = roundedStep w (body w u (start+n))
    rw [ih]

private theorem trace_get (w1 w2 w u : List ℕ) {count n : ℕ} (hn : n<count) :
    (traceRows w1 w2 w count u)[n]? = some (finish w1 w2 (body w u n)) := by
  induction count generalizing u n with
  | zero => omega
  | succ count ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [show (traceRows w1 w2 w (count+1) u)[n+1]? =
        (traceRows w1 w2 w count (roundedStep w u))[n]? from rfl]
      rw [ih _ (by omega),body_push]

theorem raw_sum_finish (B n : ℕ) (w1 w2 w3 : List ℕ) :
    (roundedSchedule B (weights n w1 w2 w3)).sum =
      finish w1 w2 (body w3 (startState B w1 w2) n) := by
  have hh (u : List ℕ) :
      (List.replicate n w3).foldr roundedStep u = body w3 u n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ,List.foldr_cons,body,ih]
  simp only [roundedSchedule,weights,List.foldr_cons,List.foldr_append,List.foldr_nil,hh,finish,startState]

theorem momentRange_get (B start : ℕ) (w1 w2 w3 : List ℕ)
    {count i : ℕ} (hi : i<count) :
    (momentRange B start count w1 w2 w3)[i]? =
      some ((roundedSchedule B (weights (start+i) w1 w2 w3)).sum) := by
  rw [momentRange,trace_get _ _ _ _ hi,body_add,raw_sum_finish]

theorem rounded_range_check {B start : ℕ} {caps w1 w2 w3 : List ℕ}
    (h : rangeCheck B start caps w1 w2 w3 = true) {j : ℕ} (hj : j<caps.length) :
    (roundedSchedule B (weights (start+j) w1 w2 w3)).sum ≤ caps[j]*scale*2^(B+1) := by
  let r := (roundedSchedule B (weights (start+j) w1 w2 w3)).sum
  let f := fun a c : ℕ => decide (a ≤ c*scale*2^(B+1))
  let zs := (momentRange B start caps.length w1 w2 w3).zipWith f caps
  have hm : zs[j]? = some (f r caps[j]) := by
    dsimp only [zs]
    rw [List.getElem?_zipWith,momentRange_get _ _ _ _ _ hj,List.getElem?_eq_getElem hj]
  exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_of_getElem? hm))

end GBLinnikDir6
#print axioms GBLinnikDir6.rounded_range_check
