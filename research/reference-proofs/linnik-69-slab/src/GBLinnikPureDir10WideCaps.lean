import GBLinnikPureDir10WideData
import GBLinnikGateFreeWeightLinkGeneral

namespace GBLinnikPureDir7.Wide10
open GBLinnikGateFree

def p : ℚ := -7/25
def q : ℚ := 24/25
def t : ℚ := 39/5

def weightRowCheck (j : ℕ) : Bool :=
  decide (FP.fixedGridTransferWeight p q (t/3) 4096 j ≤ W1.getD j 0)
def weightBlockCheck (s : ℕ) : Bool :=
  (List.range 64).all (fun k => weightRowCheck (s*64+k))

theorem caps_of_blocks (h : ∀ s : Fin 64, weightBlockCheck s.val = true) :
    rawCap 11 p q (t/3) W1 := by
  intro j
  have hj : j.val < 4096 := j.isLt
  let s : Fin 64 := ⟨j.val/64,by omega⟩
  have hs := h s
  unfold weightBlockCheck at hs
  have hz := List.all_eq_true.mp hs (j.val%64) (List.mem_range.mpr (by omega))
  have he : s.val*64+j.val%64 = j.val := by
    change j.val/64*64+j.val%64 = j.val
    omega
  rw [he] at hz
  exact of_decide_eq_true hz
end GBLinnikPureDir7.Wide10
