import GBLinnikHighQ2ScalarBridge
import GBLinnikRootPolygonBridge
import GBLinnikHighQ2Scalars0
import GBLinnikHighQ2Scalars1
import GBLinnikHighQ2Scalars2
import GBLinnikHighQ2Scalars3
import GBLinnikHighQ2Scalars4
import GBLinnikHighQ2Scalars5
import GBLinnikHighQ2Scalars6
import GBLinnikHighQ2Scalars7
namespace GBLinnikHighQ2
open Set MeasureTheory GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
open GBLinnikTableArithmetic GBLinnikTable GBLinnikTableInterface GBLinnikRootPolygonBridge
open GBLinnikHighQ2Actual
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000
def MomentCaps : Prop :=
  ∀ (L : ℕ), 86≤L → L≤139 → ∀ k : Fin 2, (k.val=0 ∨ L≤116) →
    moment p q (highTilt k) (L-4) ≤ (highCap L k:ℝ)

end GBLinnikHighQ2
