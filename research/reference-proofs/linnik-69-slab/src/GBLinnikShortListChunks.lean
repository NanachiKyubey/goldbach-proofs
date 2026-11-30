import GBLinnikShortGateFreeCommon
namespace GBLinnikShortListChunks

theorem equal1024 (f : ℕ → ℕ) (w : List ℕ) (hLen : w.length=1024)
    (h : ∀ k : Fin 8, (List.range' (128*k.val) 128).map f = (w.drop (128*k.val)).take 128) :
    (List.range 1024).map f = w := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j<1024
  · let b : Fin 8 := ⟨j/128, by omega⟩
    let r := j%128
    have hr : r<128 := Nat.mod_lt _ (by decide)
    have he : 128*b.val+r=j := by dsimp [b,r]; omega
    have hh := congrArg (fun l : List ℕ => l[r]?) (h b)
    have hc : some (f (128*b.val+r)) = w[128*b.val+r]? := by
      simpa only [List.getElem?_map,List.getElem?_range',hr,if_pos,one_mul,mul_one,
        Option.map_some,List.getElem?_take_of_lt hr,List.getElem?_drop] using hh
    rw [List.getElem?_map,List.getElem?_range hj,Option.map_some]
    simpa only [he] using hc
  · have h1 : ((List.range 1024).map f).length≤j := by simp; omega
    have h2 : w.length≤j := by omega
    rw [List.getElem?_eq_none h1,List.getElem?_eq_none h2]

#print axioms equal1024
end GBLinnikShortListChunks
