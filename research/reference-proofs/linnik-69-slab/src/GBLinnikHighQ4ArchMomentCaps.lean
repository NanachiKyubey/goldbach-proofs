import GBLinnikHighQ4ScalarBridge
import GBLinnikRootPolygonBridge
import GBLinnikHighQ4Scalars0
import GBLinnikHighQ4Scalars1
import GBLinnikHighQ4Scalars2
import GBLinnikHighQ4Scalars3
import GBLinnikHighQ4Scalars4
import GBLinnikHighQ4Scalars5
import GBLinnikHighQ4Scalars6
import GBLinnikHighQ4Scalars7
namespace GBLinnikHighQ4
open Set MeasureTheory GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
open GBLinnikTableArithmetic GBLinnikTable GBLinnikTableInterface GBLinnikRootPolygonBridge
open GBLinnikHighQ4Actual
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000
def MomentCaps : Prop :=
  ∀ (L : ℕ), 86≤L → L≤139 → ∀ k : Fin 2, (k.val=0 ∨ L≤139) →
    moment p q (highTilt k) (L-4) ≤ (highCap L k:ℝ)

end GBLinnikHighQ4
