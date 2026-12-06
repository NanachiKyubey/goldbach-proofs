import Goldbach.DoubleSieve6Data225GeometryD7Part25D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part72

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk125 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 54253642320000000⟩, ⟨0, 54253638680000000⟩)
  | .score2 => (⟨0, 367719004989577044⟩, ⟨0, 367718980318474406⟩)
  | .score3 => (⟨257704783730000000, 0⟩, ⟨257704801020000000, 0⟩)
  | .score4 => (⟨1188681926665374174, 0⟩, ⟨1188682006416747876, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨367718980318474406, 0⟩, ⟨367719004989577044, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨27126819340000000, 0⟩, ⟨27126821160000000, 0⟩)

def priceD7Chunk125_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk143 compactSamplesD7Chunk143_checked ⟨0, by decide⟩]

theorem priceD7Chunk125_ledger : (compactLinkedCheck geometryD7Chunk125 priceD7Chunk125_scores priceD7Chunk125 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk125) 9330821018910720000000000000000 1518688316880) = true := by decide +kernel

theorem priceD7Chunk125_checked : compactChargeCheck geometryD7Chunk125 priceD7Chunk125 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk125_ledger).1

theorem priceD7Chunk125_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk125) 9330821018910720000000000000000 1518688316880 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk125_ledger).2

end Goldbach.DS6.Finite
