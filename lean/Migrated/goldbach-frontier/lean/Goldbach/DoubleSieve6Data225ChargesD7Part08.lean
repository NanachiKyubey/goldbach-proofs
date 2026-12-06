import Goldbach.DoubleSieve6Data225GeometryD7Part08
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part22

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk036 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 252354211427840000000⟩, ⟨0, 252354110699400000000⟩)
  | .score2 => (⟨0, 2215108551304561112960⟩, ⟨0, 2215107667132953509850⟩)
  | .score3 => (⟨1703390247220950000000, 0⟩, ⟨1703390927137920000000, 0⟩)
  | .score4 => (⟨6533166260966808864690, 0⟩, ⟨6533168868713692416384, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2215107667132953509850, 0⟩, ⟨2215108551304561112960, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨126177055349700000000, 0⟩, ⟨126177105713920000000, 0⟩)

def priceD7Chunk036_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk044 compactSamplesD7Chunk044_checked ⟨0, by decide⟩]

theorem priceD7Chunk036_ledger : (compactLinkedCheck geometryD7Chunk036 priceD7Chunk036_scores priceD7Chunk036 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk036) 9330821018910720000000000000000 7079342589471600) = true := by decide +kernel

theorem priceD7Chunk036_checked : compactChargeCheck geometryD7Chunk036 priceD7Chunk036 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk036_ledger).1

theorem priceD7Chunk036_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk036) 9330821018910720000000000000000 7079342589471600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk036_ledger).2

end Goldbach.DS6.Finite
