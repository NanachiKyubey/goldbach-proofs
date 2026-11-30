import GBLinnikHighQ3ScalarData
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch

def MomentCaps : Prop :=
  ∀ (L : ℕ), 86≤L → L≤139 → ∀ k : Fin 2, (k.val=0 ∨ L≤131) →
    moment p q (highTilt k) (L-4) ≤ (highCap L k:ℝ)

end GBLinnikHighQ3
