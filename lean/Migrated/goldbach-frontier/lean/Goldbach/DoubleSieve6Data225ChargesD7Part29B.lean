import Goldbach.DoubleSieve6Data225GeometryD7Part29B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part80

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk142 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨142001134750320000000, 0⟩, ⟨142001147954160000000, 0⟩)
  | .score2 => (⟨0, 268224225306521686686⟩, ⟨0, 268224200365950387822⟩)
  | .score3 => (⟨443753546094750000000, 0⟩, ⟨443753587356750000000, 0⟩)
  | .score4 => (⟨1582016306356790484930, 0⟩, ⟨1582016453459066979090, 0⟩)
  | .residual1 => (⟨142001134750320000000, 0⟩, ⟨142001147954160000000, 0⟩)
  | .residual2 => (⟨268224200365950387822, 0⟩, ⟨268224225306521686686, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨35500283687580000000, 0⟩, ⟨35500286988540000000, 0⟩)

def priceD7Chunk142_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk160 compactSamplesD7Chunk160_checked ⟨0, by decide⟩]

theorem priceD7Chunk142_ledger : (compactLinkedCheck geometryD7Chunk142 priceD7Chunk142_scores priceD7Chunk142 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk142) 9330821018910720000000000000000 1986499613599200) = true := by decide +kernel

theorem priceD7Chunk142_checked : compactChargeCheck geometryD7Chunk142 priceD7Chunk142 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk142_ledger).1

theorem priceD7Chunk142_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk142) 9330821018910720000000000000000 1986499613599200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk142_ledger).2

end Goldbach.DS6.Finite
