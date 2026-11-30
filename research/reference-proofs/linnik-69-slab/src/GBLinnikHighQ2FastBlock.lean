import GBLinnikHighQ2IntProjection
import GBLinnikHighQ2LocalBlocks

namespace GBLinnikHighQ2
open GBLinnikGateFree.Octant GBLinnikPureDir7 GBLinnikHighQ2Actual

def fastLocal (tn td : ℤ) (w : List ℕ) (k n : ℕ) : List Bool :=
  (List.range' k n).zipWith (fun j b => decide (fastWeight tn td j≤b)) w

theorem fastLocal_eq (tn td : ℤ) (hd : 0<td) (w : List ℕ) (k n : ℕ) :
    localValues ((tn:ℚ)/(td:ℚ)) w k n=fastLocal tn td w k n := by
  unfold localValues fastLocal
  simp only [fastWeight_eq tn td hd]

theorem octCheck_of_fastLocal {tn td : ℤ} (hd : 0<td) {w u : List ℕ} {k : ℕ}
    (hL : 256*k+256≤w.length)
    (hU : (w.drop (256*k)).take 256=u)
    (h : (fastLocal tn td u (256*k) 256).all id=true) :
    octCheck ((tn:ℚ)/(td:ℚ)) w k=true := by
  apply localValues_check hL hU
  simpa only [fastLocal_eq tn td hd] using h

#print axioms octCheck_of_fastLocal

end GBLinnikHighQ2
