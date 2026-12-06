import Goldbach.DoubleSieve6Data225GeometryD5Part10B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD5Part20

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD5Chunk049 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 23692134231584980140000000⟩, ⟨0, 23692099239637097120000000⟩)
  | .score2 => (⟨10104324118668174864317524, 0⟩, ⟨10104335802188115109301442, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨3874499557667241140689220, 0⟩, ⟨3874504117937213856737630, 0⟩)
  | .residual1 => (⟨3346755574331282760000000, 0⟩, ⟨3346758502975074560000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨3346755574331282760000000, 0⟩, ⟨3346758502975074560000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨22634234556912741880000000, 0⟩, ⟨22634260779896739340000000, 0⟩)

def priceD5Chunk049_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk077 compactSamplesD5Chunk077_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk078 compactSamplesD5Chunk078_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk078 compactSamplesD5Chunk078_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk078 compactSamplesD5Chunk078_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk079 compactSamplesD5Chunk079_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk079 compactSamplesD5Chunk079_checked ⟨1, by decide⟩]

theorem priceD5Chunk049_ledger : (compactLinkedCheck geometryD5Chunk049 priceD5Chunk049_scores priceD5Chunk049 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk049) 18139852800000000 544870854) = true := by decide +kernel

theorem priceD5Chunk049_checked : compactChargeCheck geometryD5Chunk049 priceD5Chunk049 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk049_ledger).1

theorem priceD5Chunk049_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk049) 18139852800000000 544870854 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk049_ledger).2

end Goldbach.DS6.Finite
