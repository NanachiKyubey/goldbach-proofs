import Goldbach.DoubleSieve6Data225GeometryD7Part05C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part16

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk023 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 355614642405240000000⟩, ⟨0, 355614504888160000000⟩)
  | .score2 => (⟨0, 3121505406642316142310⟩, ⟨0, 3121504199548294866040⟩)
  | .score3 => (⟨2400397907995080000000, 0⟩, ⟨2400398836235370000000, 0⟩)
  | .score4 => (⟨9206462612424831480216, 0⟩, ⟨9206466172588542991374, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3121504199548294866040, 0⟩, ⟨3121505406642316142310, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨177807252444080000000, 0⟩, ⟨177807321202620000000, 0⟩)

def priceD7Chunk023_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk031 compactSamplesD7Chunk031_checked ⟨0, by decide⟩]

theorem priceD7Chunk023_ledger : (compactLinkedCheck geometryD7Chunk023 priceD7Chunk023_scores priceD7Chunk023 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk023) 9330821018910720000000000000000 9979396663257000) = true := by decide +kernel

theorem priceD7Chunk023_checked : compactChargeCheck geometryD7Chunk023 priceD7Chunk023 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk023_ledger).1

theorem priceD7Chunk023_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk023) 9330821018910720000000000000000 9979396663257000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk023_ledger).2

end Goldbach.DS6.Finite
