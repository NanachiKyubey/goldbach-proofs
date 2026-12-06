import Goldbach.DoubleSieve6Data225GeometryD7Part33B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part91

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk162 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 660481376138100000000⟩, ⟨0, 660481205360450000000⟩)
  | .score2 => (⟨0, 3052890464186343991716⟩, ⟨0, 3052889674814413128762⟩)
  | .score3 => (⟨2113539857153440000000, 0⟩, ⟨2113540403641920000000, 0⟩)
  | .score4 => (⟨11642289499230261014942, 0⟩, ⟨11642292509524611802956, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3052889674814413128762, 0⟩, ⟨3052890464186343991716, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨264192482144180000000, 0⟩, ⟨264192550455240000000, 0⟩)

def priceD7Chunk162_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk181 compactSamplesD7Chunk181_checked ⟨0, by decide⟩]

theorem priceD7Chunk162_ledger : (compactLinkedCheck geometryD7Chunk162 priceD7Chunk162_scores priceD7Chunk162 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk162) 9330821018910720000000000000000 14731639432927200) = true := by decide +kernel

theorem priceD7Chunk162_checked : compactChargeCheck geometryD7Chunk162 priceD7Chunk162 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk162_ledger).1

theorem priceD7Chunk162_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk162) 9330821018910720000000000000000 14731639432927200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk162_ledger).2

end Goldbach.DS6.Finite
