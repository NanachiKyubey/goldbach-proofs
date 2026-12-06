import Goldbach.DoubleSieve6Data225GeometryD7Part33D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part92

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk164 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 40637093004330000000⟩, ⟨0, 40637076723770000000⟩)
  | .score2 => (⟨0, 848863334934033047802⟩, ⟨0, 848862994851378643338⟩)
  | .score3 => (⟨812741534475400000000, 0⟩, ⟨812741860086600000000, 0⟩)
  | .score4 => (⟨3597509415940573578970, 0⟩, ⟨3597510857222098205130, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨848862994851378643338, 0⟩, ⟨848863334934033047802, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨81274153447540000000, 0⟩, ⟨81274186008660000000, 0⟩)

def priceD7Chunk164_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk183 compactSamplesD7Chunk183_checked ⟨0, by decide⟩]

theorem priceD7Chunk164_ledger : (compactLinkedCheck geometryD7Chunk164 priceD7Chunk164_scores priceD7Chunk164 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk164) 9330821018910720000000000000000 4525378908321600) = true := by decide +kernel

theorem priceD7Chunk164_checked : compactChargeCheck geometryD7Chunk164 priceD7Chunk164 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk164_ledger).1

theorem priceD7Chunk164_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk164) 9330821018910720000000000000000 4525378908321600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk164_ledger).2

end Goldbach.DS6.Finite
