import Goldbach.DoubleSieve6Data225GeometryD7Part45B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part128

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk225 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 156015756047080000000⟩, ⟨0, 156015678877740000000⟩)
  | .score2 => (⟨0, 654441570789821413124⟩, ⟨0, 654441301201310531762⟩)
  | .score3 => (⟨899335266883571683170, 0⟩, ⟨899335612507078030900, 0⟩)
  | .score4 => (⟨3891188144743733827394, 0⟩, ⟨3891189672463983273868, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨654441301201310531762, 0⟩, ⟨654441570789821413124, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨106619249900980000000, 0⟩, ⟨106619291814600000000, 0⟩)

def priceD7Chunk225_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk255 compactSamplesD7Chunk255_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk256 compactSamplesD7Chunk256_checked ⟨0, by decide⟩]

theorem priceD7Chunk225_ledger : (compactLinkedCheck geometryD7Chunk225 priceD7Chunk225_scores priceD7Chunk225 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk225) 9330821018910720000000000000000 5883723801118800) = true := by decide +kernel

theorem priceD7Chunk225_checked : compactChargeCheck geometryD7Chunk225 priceD7Chunk225 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk225_ledger).1

theorem priceD7Chunk225_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk225) 9330821018910720000000000000000 5883723801118800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk225_ledger).2

end Goldbach.DS6.Finite
