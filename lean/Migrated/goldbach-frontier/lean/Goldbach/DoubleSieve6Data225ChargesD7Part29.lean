import Goldbach.DoubleSieve6Data225GeometryD7Part29
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part80

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk141 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨161475534066200000000, 0⟩, ⟨161475555889360000000, 0⟩)
  | .score2 => (⟨0, 735610493427330588420⟩, ⟨0, 735610394010763125150⟩)
  | .score3 => (⟨888115437364100000000, 0⟩, ⟨888115557391480000000, 0⟩)
  | .score4 => (⟨3580014424793212849030, 0⟩, ⟨3580014908626432824884, 0⟩)
  | .residual1 => (⟨161475534066200000000, 0⟩, ⟨161475555889360000000, 0⟩)
  | .residual2 => (⟨735610394010763125150, 0⟩, ⟨735610493427330588420, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨80737767033100000000, 0⟩, ⟨80737777944680000000, 0⟩)

def priceD7Chunk141_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk159 compactSamplesD7Chunk159_checked ⟨0, by decide⟩]

theorem priceD7Chunk141_ledger : (compactLinkedCheck geometryD7Chunk141 priceD7Chunk141_scores priceD7Chunk141 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk141) 9330821018910720000000000000000 4527774440854560) = true := by decide +kernel

theorem priceD7Chunk141_checked : compactChargeCheck geometryD7Chunk141 priceD7Chunk141 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk141_ledger).1

theorem priceD7Chunk141_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk141) 9330821018910720000000000000000 4527774440854560 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk141_ledger).2

end Goldbach.DS6.Finite
