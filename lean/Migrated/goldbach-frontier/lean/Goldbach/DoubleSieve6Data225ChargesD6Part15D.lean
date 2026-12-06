import Goldbach.DoubleSieve6Data225GeometryD6Part15D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part32

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk075 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3171534962063153880000000⟩, ⟨0, 3171533304864626880000000⟩)
  | .score2 => (⟨0, 3288998362428262428850988⟩, ⟨0, 3288996643852460264008288⟩)
  | .score3 => (⟨3171533304864626880000000, 0⟩, ⟨3171534962063153880000000, 0⟩)
  | .score4 => (⟨3288996115263576119903808, 0⟩, ⟨3288997833839102084992008, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3288996643852460264008288, 0⟩, ⟨3288998362428262428850988, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨528588884144104480, 0⟩, ⟨528589160343858980, 0⟩)
  | .rough => (⟨528588884144104480000000, 0⟩, ⟨528589160343858980000000, 0⟩)

def priceD6Chunk075_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk064 compactSamplesD6Chunk064_checked ⟨1, by decide⟩]

theorem priceD6Chunk075_ledger : (compactLinkedCheck geometryD6Chunk075 priceD6Chunk075_scores priceD6Chunk075 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk075) 146932807680000000000000 7646857319400) = true := by decide +kernel

theorem priceD6Chunk075_checked : compactChargeCheck geometryD6Chunk075 priceD6Chunk075 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk075_ledger).1

theorem priceD6Chunk075_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk075) 146932807680000000000000 7646857319400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk075_ledger).2

end Goldbach.DS6.Finite
