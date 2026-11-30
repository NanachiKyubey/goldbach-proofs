import GBLinnikHighAxisOctant

namespace GBLinnikHighAxisShard
open GBLinnikPureDir7 GBLinnikGateFree

def values (p q : ℚ) (a : ℚ) (w : List ℕ) (k : ℕ) : List Bool :=
  (List.range' (64*k) 64).zipWith (fun j b =>
    decide (FP.fixedGridTransferWeight p q a 4096 j ≤ b)) (w.drop (64*k))

def check (p q a : ℚ) (w : List ℕ) (k : ℕ) : Bool := (values p q a w k).all id

theorem rawCap_of_shards {p q a : ℚ} {w : List ℕ}
    (hLen : w.length=4096) (h : ∀ k : Fin 64, check p q a w k = true) :
    rawCap 11 p q a w := by
  intro i
  let j := i.val
  have hj : j<4096 := i.isLt
  let k : Fin 64 := ⟨j/64,by omega⟩
  let r := j%64
  have hr : r<64 := Nat.mod_lt _ (by decide)
  have he : j=64*k.val+r := by dsimp [k,r]; omega
  have hR : r<(values p q a w k.val).length := by
    simp [values,hLen]
    omega
  have ht := (List.all_eq_true.mp (h k)) (values p q a w k.val)[r] (List.getElem_mem hR)
  change (values p q a w k.val)[r]=true at ht
  have hJ : 64*k.val+r < w.length := by rw [←he,hLen]; exact hj
  change FP.fixedGridTransferWeight p q a 4096 j ≤ w.getD j 0
  rw [he]
  exact of_decide_eq_true (by
    simpa only [values, List.getElem_zipWith, List.getElem_range', List.getElem_drop,
      Nat.one_mul, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hJ,
      Option.getD_some] using ht)

#print axioms rawCap_of_shards
end GBLinnikHighAxisShard
