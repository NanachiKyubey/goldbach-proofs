import GBLinnikShortQ1WeightsCommon

namespace GBLinnikShortQ1Weights

def weightBlock (f : ℕ→ℕ) (w : List ℕ) (s : ℕ) : Bool :=
  ((List.range 64).zipWith (fun k v => decide (f (s*64+k)=v)) (w.drop (s*64))).all id

theorem weight_of_blocks {f : ℕ→ℕ} {w : List ℕ} (hLen : w.length=1024)
    (h : ∀ s : Fin 16, weightBlock f w s.val=true) :
    (List.range 1024).map f = w := by
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range,hLen]
  · intro j hj hj'
    rw [List.getElem_map,List.getElem_range]
    have hj0 : j < 1024 := by simpa only [hLen] using hj'
    let s : Fin 16 := ⟨j/64,by omega⟩
    let k := j%64
    have hk : k < 64 := Nat.mod_lt _ (by decide)
    have he : s.val*64+k=j := by
      change j/64*64+j%64=j
      omega
    let z := (List.range 64).zipWith (fun k v => decide (f (s.val*64+k)=v)) (w.drop (s.val*64))
    have hz : k < z.length := by
      dsimp [z]
      simp only [List.length_zipWith,List.length_range,List.length_drop,hLen]
      omega
    have h0 : z.all id = true := h s
    have ha := List.all_eq_true.mp h0 z[k] (List.getElem_mem hz)
    dsimp only [z,id_eq] at ha
    rw [List.getElem_zipWith,List.getElem_range,List.getElem_drop] at ha
    simp only [he] at ha
    exact of_decide_eq_true ha

end GBLinnikShortQ1Weights
#print axioms GBLinnikShortQ1Weights.weight_of_blocks
