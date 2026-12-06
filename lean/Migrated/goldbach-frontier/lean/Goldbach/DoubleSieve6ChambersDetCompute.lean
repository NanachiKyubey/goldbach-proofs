import Goldbach.DoubleSieve5ScoreAuxCompute

/-! Determinants in natural-number lanes by expansion along a row. -/

namespace Goldbach.DS6.Finite

open DS5Score (Lanes)

def laneNeg (a : Lanes) : Lanes := ⟨a.neg, a.pos⟩

def laneMul (a b : Lanes) : Lanes :=
  ⟨a.pos * b.pos + a.neg * b.neg, a.pos * b.neg + a.neg * b.pos⟩

def laneAbs (a : Lanes) : ℕ := (a.pos - a.neg) + (a.neg - a.pos)

def laneSubNat (a b : ℕ) : Lanes := ⟨a - b, b - a⟩

/-- Expanding from the first row also allows zero entries to be skipped. -/
def determinant : (n : ℕ) → (Fin n → Fin n → Lanes) → Lanes
  | 0, _ => ⟨1, 0⟩
  | n + 1, M => Lanes.sum ((List.finRange (n + 1)).map fun j =>
    let pivot := M 0 j
    if pivot.pos = pivot.neg then ⟨0, 0⟩ else
      let term := laneMul pivot (determinant n fun i l => M i.succ (j.succAbove l))
      if j.val % 2 = 0 then term else laneNeg term)

end Goldbach.DS6.Finite
