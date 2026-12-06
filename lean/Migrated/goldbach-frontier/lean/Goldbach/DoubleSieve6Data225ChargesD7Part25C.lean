import Goldbach.DoubleSieve6Data225GeometryD7Part25C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part71

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk124 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1044240181120000000⟩, ⟨0, 1044239318400000000⟩)
  | .score2 => (⟨0, 3944906147120902320⟩, ⟨0, 3944902887957452400⟩)
  | .score3 => (⟨2088478636800000000, 0⟩, ⟨2088480362240000000, 0⟩)
  | .score4 => (⟨11381481231768751440, 0⟩, ⟨11381490634815845392, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3944902887957452400, 0⟩, ⟨3944906147120902320, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨261059829600000000, 0⟩, ⟨261060045280000000, 0⟩)

def priceD7Chunk124_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk142 compactSamplesD7Chunk142_checked ⟨0, by decide⟩]

theorem priceD7Chunk124_ledger : (compactLinkedCheck geometryD7Chunk124 priceD7Chunk124_scores priceD7Chunk124 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk124) 9330821018910720000000000000000 14652529872120) = true := by decide +kernel

theorem priceD7Chunk124_checked : compactChargeCheck geometryD7Chunk124 priceD7Chunk124 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk124_ledger).1

theorem priceD7Chunk124_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk124) 9330821018910720000000000000000 14652529872120 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk124_ledger).2

end Goldbach.DS6.Finite
