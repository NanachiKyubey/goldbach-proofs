import GBLinnikTransferRunCache
import GBLinnikTransferAxisWeightGen
import GBLinnikTransferFirstAxisNumbers

namespace GBLinnikTransfer
open Finset

def firstAxisWeight (c : ℚ) : Vector ℕ (2^12) :=
  Vector.ofFn (fun j => axisWeightI c 2048 j)

def firstAxisPack : List (RunState → ℕ) × (RunState → ℕ) :=
  let w₁ := firstAxisWeight (29/60)
  let w₂ := firstAxisWeight (29/30)
  let w₃ := firstAxisWeight (29/20)
  let weight (w : Vector ℕ (2^12)) (j : RunState) := vectorRead w j.1
  (weight w₁ :: weight w₂ :: List.replicate 67 (weight w₃) ++ [weight w₂],
    fun j => 2*weight w₁ j)

def firstAxisTotal : ℕ :=
  let pack := firstAxisPack
  let t := RunTable.backward (B:=12) (M:=35) axisScale 36 1 pack.1 (RunTable.ofWeight pack.2)
  ∑ j ∈ range (2^12), t.get (runInit 12 j)

theorem firstAxisTotal_eq_schedule :
    firstAxisTotal = ∑ j ∈ range (2^12), guardedScheduleNat axisScale
      (runRows 12 35 36 1 firstAxisPack.1) firstAxisPack.2 (runInit 12 j) := by
  unfold firstAxisTotal
  apply Finset.sum_congr rfl
  intro j hj
  apply RunTable.backward_eq
  have h := Finset.mem_range.mp hj
  unfold runInit
  refine ⟨h, ?_, ?_⟩
  · split <;> norm_num
  · intro h'
    simp only [ite_eq_right h']

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
#eval firstAxisTotal

#print axioms firstAxisTotal_eq_schedule
end GBLinnikTransfer
