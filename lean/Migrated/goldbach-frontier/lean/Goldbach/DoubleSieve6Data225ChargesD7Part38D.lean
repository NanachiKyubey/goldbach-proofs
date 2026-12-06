import Goldbach.DoubleSieve6Data225GeometryD7Part38D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part104

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk189 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1048341105297220000000⟩, ⟨0, 1048340976040760000000⟩)
  | .score2 => (⟨0, 8386723915174565103066⟩, ⟨0, 8386722881123492608428⟩)
  | .score3 => (⟨8386727808326080000000, 0⟩, ⟨8386728842377760000000, 0⟩)
  | .score4 => (⟨46690685300366698640324, 0⟩, ⟨46690691057150831692078, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨8386722881123492608428, 0⟩, ⟨8386723915174565103066, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1048340976040760000000, 0⟩, ⟨1048341105297220000000, 0⟩)

def priceD7Chunk189_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk208 compactSamplesD7Chunk208_checked ⟨0, by decide⟩]

theorem priceD7Chunk189_ledger : (compactLinkedCheck geometryD7Chunk189 priceD7Chunk189_scores priceD7Chunk189 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk189) 9330821018910720000000000000000 58114537884375840) = true := by decide +kernel

theorem priceD7Chunk189_checked : compactChargeCheck geometryD7Chunk189 priceD7Chunk189 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk189_ledger).1

theorem priceD7Chunk189_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk189) 9330821018910720000000000000000 58114537884375840 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk189_ledger).2

end Goldbach.DS6.Finite
