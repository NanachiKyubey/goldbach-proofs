import Goldbach.DoubleSieve6Data225GeometryD7Part34E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part95

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk170 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 69843613858750000000⟩, ⟨0, 69843597115400000000⟩)
  | .score2 => (⟨0, 1396871620645029727750⟩, ⟨0, 1396871285778187115240⟩)
  | .score3 => (⟨1327028345192600000000, 0⟩, ⟨1327028663316250000000, 0⟩)
  | .score4 => (⟨6186700308425532182280, 0⟩, ⟨6186701791540561866750, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1396871285778187115240, 0⟩, ⟨1396871620645029727750, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨139687194230800000000, 0⟩, ⟨139687227717500000000, 0⟩)

def priceD7Chunk170_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk189 compactSamplesD7Chunk189_checked ⟨0, by decide⟩]

theorem priceD7Chunk170_ledger : (compactLinkedCheck geometryD7Chunk170 priceD7Chunk170_scores priceD7Chunk170 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk170) 9330821018910720000000000000000 7783456106314980) = true := by decide +kernel

theorem priceD7Chunk170_checked : compactChargeCheck geometryD7Chunk170 priceD7Chunk170 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk170_ledger).1

theorem priceD7Chunk170_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk170) 9330821018910720000000000000000 7783456106314980 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk170_ledger).2

end Goldbach.DS6.Finite
