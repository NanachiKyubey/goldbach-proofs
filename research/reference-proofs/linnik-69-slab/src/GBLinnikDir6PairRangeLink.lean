import GBLinnikDir6PairRange
import GBLinnikDir6PairCheckpointLink

namespace GBLinnikDir6
open GBLinnikGateFree

private theorem paired_body_push (w u : List ℕ) (n : ℕ) :
    pairedBody w (pairedAdvance w u) n=pairedBody w u (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pairedBody,ih]

private theorem scan_get (w1 w2 w u : List ℕ) {count i : ℕ} (h : i<count) :
    (pairedScan w1 w2 w count u)[i]?=some (pairedFinish w1 w2 (pairedBody w u i)) := by
  induction count generalizing i u with
  | zero => omega
  | succ count ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [show (pairedScan w1 w2 w (count+1) u)[i+1]? =
        (pairedScan w1 w2 w count (pairedAdvance w u))[i]? from rfl]
      rw [ih _ (by omega),paired_body_push]

theorem paired_batch {B start : ℕ} {w1 w2 w3 u caps : List ℕ}
    (h1 : w1.length=2^(B+1)) (h2 : w2.length=2^(B+1)) (h3 : w3.length=2^(B+1))
    (hDom : dominated (pairedBody w3 (pairedStart B w1 w2) start) u)
    (hU : pairedCheck B w1 w2 w3 u caps=true) {i : ℕ} (hi : i<caps.length) :
    (roundedSchedule B (weights (start+i) w1 w2 w3)).sum ≤ caps[i]*scale*2^(B+1) := by
  apply paired_window h1 h2 h3 hDom
  let raw := pairedFinish w1 w2 (pairedBody w3 u i)
  let f := fun a b : ℕ => decide (a≤b*scale*2^(B+1))
  let zs := (pairedScan w1 w2 w3 caps.length u).zipWith f caps
  have hz : zs[i]?=some (f raw caps[i]) := by
    dsimp only [zs,raw]
    rw [List.getElem?_zipWith,scan_get _ _ _ _ hi,List.getElem?_eq_getElem hi]
  exact of_decide_eq_true (List.all_eq_true.mp hU _ (List.mem_of_getElem? hz))

end GBLinnikDir6
#print axioms GBLinnikDir6.paired_batch
