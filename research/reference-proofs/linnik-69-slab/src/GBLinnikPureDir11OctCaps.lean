import GBLinnikPureDir11OctData
import GBLinnikGateFreeOctantMomentCap
import GBLinnikGateFreeOctantTreeProof
import GBLinnikPureDir11OctWitness

namespace GBLinnikPureDir7.Wide11Oct
open GBLinnikGateFree Octant

def p : ℚ := -12/37
def q : ℚ := 35/37
def t : ℚ := 143/20

def weightBlockCheck (s : ℕ) : Bool :=
  ((List.range 64).zipWith (fun k w =>
    decide (octantWeightUsing p q (t/3) 512 Ttree (s*64+k) ≤ w)) (W1.drop (s*64))).all id

theorem caps_of_blocks (h : ∀ s : Fin 64, weightBlockCheck s.val = true) :
    ∀ j : Fin (2^(11+1)), octantWeightUsing p q (t/3) 512 Ttree j.val ≤ readPow W1 j := by
  intro j
  have hj : j.val < 4096 := j.isLt
  let s : Fin 64 := ⟨j.val/64,by omega⟩
  let k := j.val%64
  have hk : k < 64 := Nat.mod_lt _ (by decide)
  have he : s.val*64+k=j.val := by
    change j.val/64*64+j.val%64=j.val
    omega
  have hw : j.val < W1.length := by rw [lenW1]; exact hj
  let z := (List.range 64).zipWith (fun k w =>
    decide (octantWeightUsing p q (t/3) 512 Ttree (s.val*64+k) ≤ w)) (W1.drop (s.val*64))
  have hz : k < z.length := by
    dsimp [z]
    simp only [List.length_zipWith,List.length_range,List.length_drop,lenW1]
    omega
  have h0 : z.all id = true := h s
  have ha := List.all_eq_true.mp h0 z[k] (List.getElem_mem hz)
  dsimp only [z,id_eq] at ha
  rw [List.getElem_zipWith,List.getElem_range,List.getElem_drop] at ha
  simp only [he] at ha
  rw [readPow_get _ _ hw]
  exact of_decide_eq_true ha

end GBLinnikPureDir7.Wide11Oct
