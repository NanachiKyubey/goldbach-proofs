import GBLinnikHighQ5IntProjection
import GBLinnikHighQ5LocalBlocks

namespace GBLinnikHighQ5
open GBLinnikGateFree.Octant GBLinnikPureDir7 GBLinnikHighQ5Actual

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



end GBLinnikHighQ5

namespace GBLinnikHighQ5
private theorem fastLocal_all_split2 {a b : ℤ} {w : List ℕ} {k m n : ℕ}
    (hl : m≤w.length)
    (h₁ : (fastLocal a b (w.take m) k m).all id=true)
    (h₂ : (fastLocal a b (w.drop m) (k+m) n).all id=true) :
    (fastLocal a b w k (m+n)).all id=true := by
  unfold fastLocal at *
  rw [←List.range'_append_1 (s:=k) (m:=m) (n:=n)]
  nth_rw 1 [←List.take_append_drop m w]
  rw [List.zipWith_append (by simp [Nat.min_eq_left hl]), List.all_append, h₁, h₂]
  rfl

theorem fastLocal_all_split {a b : ℤ} {w : List ℕ} {k : ℕ}
    (hl : w.length=256)
    (h0 : (fastLocal a b ((w.drop 0).take 64) k 64).all id=true)
    (h1 : (fastLocal a b ((w.drop 64).take 64) (k+64) 64).all id=true)
    (h2 : (fastLocal a b ((w.drop 128).take 64) (k+128) 64).all id=true)
    (h3 : (fastLocal a b ((w.drop 192).take 64) (k+192) 64).all id=true) :
    (fastLocal a b w k 256).all id=true := by
  have h3' : (fastLocal a b (w.drop 192) (k+192) 64).all id=true := by
    simpa only [List.take_of_length_le (by simp [List.length_drop,hl] : (w.drop 192).length≤64)] using h3
  have h2' := fastLocal_all_split2 (w:=w.drop 128) (m:=64) (n:=64)
    (k:=k+128) (by simp [List.length_drop,hl]) h2
    (by simpa only [List.drop_drop,Nat.add_assoc,Nat.reduceAdd] using h3')
  have h1' := fastLocal_all_split2 (w:=w.drop 64) (m:=64) (n:=128)
    (k:=k+64) (by simp [List.length_drop,hl]) h1
    (by simpa only [List.drop_drop,Nat.add_assoc,Nat.reduceAdd] using h2')
  exact fastLocal_all_split2 (m:=64) (n:=192) (by simp [hl]) (by simpa only [List.drop_zero] using h0) h1'

end GBLinnikHighQ5
