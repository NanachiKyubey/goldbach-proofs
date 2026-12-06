import Goldbach.DoubleSieve6Data225GeometryD7Part28C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part78

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk138 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨60003578184920000000, 0⟩, ⟨60003582190200000000, 0⟩)
  | .score2 => (⟨0, 286683641900394790590⟩, ⟨0, 286683622764066336214⟩)
  | .score3 => (⟨345020574563290000000, 0⟩, ⟨345020597593650000000, 0⟩)
  | .score4 => (⟨1329543315469123443542, 0⟩, ⟨1329543404217051678270, 0⟩)
  | .residual1 => (⟨60003578184920000000, 0⟩, ⟨60003582190200000000, 0⟩)
  | .residual2 => (⟨286683622764066336214, 0⟩, ⟨286683641900394790590, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨30001789092460000000, 0⟩, ⟨30001791095100000000, 0⟩)

def priceD7Chunk138_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk156 compactSamplesD7Chunk156_checked ⟨0, by decide⟩]

theorem priceD7Chunk138_ledger : (compactLinkedCheck geometryD7Chunk138 priceD7Chunk138_scores priceD7Chunk138 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk138) 9330821018910720000000000000000 1679339081853720) = true := by decide +kernel

theorem priceD7Chunk138_checked : compactChargeCheck geometryD7Chunk138 priceD7Chunk138 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk138_ledger).1

theorem priceD7Chunk138_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk138) 9330821018910720000000000000000 1679339081853720 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk138_ledger).2

end Goldbach.DS6.Finite
