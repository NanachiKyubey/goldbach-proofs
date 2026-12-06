import Goldbach.DoubleSieve6Data225GeometryD7Part21E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part58

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk105 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2322655615620000000⟩, ⟨0, 2322654131490000000⟩)
  | .score2 => (⟨0, 9843974857597109670⟩, ⟨0, 9843967826431522320⟩)
  | .score3 => (⟨9563631676680000000, 0⟩, ⟨9563639137080000000, 0⟩)
  | .score4 => (⟨44580705661738895444, 0⟩, ⟨44580739680297577618, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨9843967826431522320, 0⟩, ⟨9843974857597109670, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨874707249280000000, 0⟩, ⟨874707909020000000, 0⟩)

def priceD7Chunk105_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk115 compactSamplesD7Chunk115_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk116 compactSamplesD7Chunk116_checked ⟨0, by decide⟩]

theorem priceD7Chunk105_ledger : (compactLinkedCheck geometryD7Chunk105 priceD7Chunk105_scores priceD7Chunk105 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk105) 9330821018910720000000000000000 48550814785200) = true := by decide +kernel

theorem priceD7Chunk105_checked : compactChargeCheck geometryD7Chunk105 priceD7Chunk105 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk105_ledger).1

theorem priceD7Chunk105_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk105) 9330821018910720000000000000000 48550814785200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk105_ledger).2

end Goldbach.DS6.Finite
