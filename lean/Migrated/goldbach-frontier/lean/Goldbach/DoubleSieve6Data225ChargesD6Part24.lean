import Goldbach.DoubleSieve6Data225GeometryD6Part24
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part53

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk116 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 78064584630063480000000⟩, ⟨0, 78064538293836120000000⟩)
  | .score2 => (⟨0, 254432647993739647719000⟩, ⟨0, 254432496972004489411000⟩)
  | .score3 => (⟨260215127646120400000000, 0⟩, ⟨260215282100211600000000, 0⟩)
  | .score4 => (⟨428487418993434153353624, 0⟩, ⟨428487673327743960538296, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨254432496972004489411000, 0⟩, ⟨254432647993739647719000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨52043025529224080000000, 0⟩, ⟨52043056420042320000000, 0⟩)

def priceD6Chunk116_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk105 compactSamplesD6Chunk105_checked ⟨0, by decide⟩]

theorem priceD6Chunk116_ledger : (compactLinkedCheck geometryD6Chunk116 priceD6Chunk116_scores priceD6Chunk116 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk116) 146932807680000000000000 679593549960) = true := by decide +kernel

theorem priceD6Chunk116_checked : compactChargeCheck geometryD6Chunk116 priceD6Chunk116 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk116_ledger).1

theorem priceD6Chunk116_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk116) 146932807680000000000000 679593549960 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk116_ledger).2

end Goldbach.DS6.Finite
