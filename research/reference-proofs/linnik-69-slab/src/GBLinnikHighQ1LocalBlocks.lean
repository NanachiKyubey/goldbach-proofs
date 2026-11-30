import GBLinnikHighQ1Octant

namespace GBLinnikHighQ1
set_option maxHeartbeats 1800000
open GBLinnikGateFree.Octant GBLinnikPureDir7 GBLinnikHighQ1Actual

def localValues (t : ℚ) (w : List ℕ) (start r : ℕ) : List Bool :=
  (List.range' start r).zipWith (fun j b =>
    decide (octantWeightUsing p q t 512 Ttree j ≤ b)) w

theorem localValues_check {t : ℚ} {w u : List ℕ} {k : ℕ}
    (hL : 256*k+256≤w.length)
    (hU : (w.drop (256*k)).take 256=u)
    (h : (localValues t u (256*k) 256).all id=true) :
    octCheck t w k=true := by
  unfold octCheck values localValues at *
  have hh : min (List.range' (256*k) 256).length (w.drop (256*k)).length=256 := by
    simp only [List.length_range',List.length_drop]; omega
  rw [List.zipWith_eq_zipWith_take_min,hh,List.take_of_length_le (by simp),hU]
  exact h

#print axioms localValues_check

end GBLinnikHighQ1
