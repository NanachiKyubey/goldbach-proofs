import GBLinnikHighAxisOctant
import GBLinnikGateFreeOctantCache4096
import GBLinnikHighQ2Actual

namespace GBLinnikHighQ2
open GBLinnikGateFree GBLinnikGateFree.Octant GBLinnikPureDir7 GBLinnikHighQ2Actual

def values (t : ℚ) (w : List ℕ) (k : ℕ) : List Bool :=
  (List.range' (256*k) 256).zipWith (fun j b =>
    decide (octantWeightUsing p q t 512 T4096 j ≤ b)) (w.drop (256*k))

def octCheck (t : ℚ) (w : List ℕ) (k : ℕ) : Bool := (values t w k).all id

theorem oct_of_shards {t : ℚ} {w : List ℕ}
    (hLen : w.length=4096) (h : ∀ k : Fin 16, octCheck t w k = true) :
    ∀ j : Fin (2^(11+1)), octantWeightUsing p q t 512 T4096 j.val ≤ readRaw w j := by
  intro i
  let j := i.val
  have hj : j<4096 := i.isLt
  let k : Fin 16 := ⟨j/256,by omega⟩
  let r := j%256
  have hr : r<256 := Nat.mod_lt _ (by decide)
  have he : j=256*k.val+r := by dsimp [k,r]; omega
  have hR : r<(values t w k.val).length := by
    simp [values,hLen]
    omega
  have ht := (List.all_eq_true.mp (h k)) (values t w k.val)[r] (List.getElem_mem hR)
  change (values t w k.val)[r]=true at ht
  have hJ : 256*k.val+r < w.length := by rw [←he,hLen]; exact hj
  change octantWeightUsing p q t 512 T4096 j ≤ w.getD j 0
  rw [he]
  exact of_decide_eq_true (by
    simpa only [values, List.getElem_zipWith, List.getElem_range', List.getElem_drop,
      Nat.one_mul, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hJ,
      Option.getD_some] using ht)

theorem cap_of_shards {t : ℚ} {w : List ℕ} (ht : 0≤t) (hT : t≤16) (hLen : w.length=4096)
    (hCache : ∀ k : Fin 17, cacheBlock4096 k.val=true)
    (hW : ∀ k : Fin 16, octCheck t w k = true) :
    cap 11 p q t w :=
  GBLinnikHighAxisOctant.cap_of_octant (by decide) (by decide) (by norm_num [p,q])
    ht hT (cache4096_of_blocks hCache) (oct_of_shards hLen hW)

#print axioms cap_of_shards

end GBLinnikHighQ2
