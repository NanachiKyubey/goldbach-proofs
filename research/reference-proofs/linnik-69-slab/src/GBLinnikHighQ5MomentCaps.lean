import GBLinnikHighQ5ScalarData
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ5Actual GBLinnikGateFree GBLinnikPolygon.Batch

def MomentCaps : Prop :=
  ∀ (L : ℕ), 86≤L → L≤139 → ∀ k : Fin 3, (k.val≠2 ∨ L≤94) →
    moment p q (highTilt k) (L-4) ≤ (highCap L k:ℝ)

end GBLinnikHighQ5
