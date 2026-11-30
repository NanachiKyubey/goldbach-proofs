import GBLinnikPureDir12WideData
import GBLinnikGateFreeWeightLinkGeneral

namespace GBLinnikPureDir7.Wide12
open GBLinnikGateFree

def p : ℚ := -4/5
def q : ℚ := 3/5
def t : ℚ := 11

def weightRowCheck (j : ℕ) : Bool :=
  let c := FP.fixedDirectionCap p q 1024 j
  decide (FP.fixedWeightNat (t/3) c ≤ W1.getD j 0 ∧
    FP.fixedWeightNat (2*t/3) c ≤ W2.getD j 0 ∧ FP.fixedWeightNat t c ≤ W3.getD j 0)

def weightBlockCheck (s : ℕ) : Bool :=
  (List.range 32).all (fun k => weightRowCheck (s*32+k))

/-- Thirty-two checked blocks deliver the exact first, second, and bulk
    Fejér interval upper weights to the orbit-integral proof. -/
theorem caps_of_blocks (h : ∀ s : Fin 32, weightBlockCheck s.val = true) :
    rawCap 9 p q (t/3) W1 ∧ rawCap 9 p q (2*t/3) W2 ∧ rawCap 9 p q t W3 := by
  have hall (j : Fin (2^(9+1))) :
      FP.fixedGridTransferWeight p q (t/3) 1024 j.val ≤ readRaw W1 j ∧
      FP.fixedGridTransferWeight p q (2*t/3) 1024 j.val ≤ readRaw W2 j ∧
      FP.fixedGridTransferWeight p q t 1024 j.val ≤ readRaw W3 j := by
    have hj : j.val < 1024 := j.isLt
    let s : Fin 32 := ⟨j.val/32,by omega⟩
    have hs := h s
    unfold weightBlockCheck at hs
    have hz := List.all_eq_true.mp hs (j.val%32) (List.mem_range.mpr (by omega))
    have he : s.val*32+j.val%32 = j.val := by
      change j.val/32*32+j.val%32 = j.val
      omega
    rw [he] at hz
    unfold weightRowCheck at hz
    exact of_decide_eq_true hz
  exact ⟨fun j => (hall j).1,fun j => (hall j).2.1,fun j => (hall j).2.2⟩

end GBLinnikPureDir7.Wide12

#print axioms GBLinnikPureDir7.Wide12.caps_of_blocks
