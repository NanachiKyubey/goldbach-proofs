import Goldbach.DoubleSieve6Data225GeometryD7Part06
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part17

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk026 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 208883421881640000000⟩, ⟨0, 208883356814320000000⟩)
  | .score2 => (⟨0, 1833531730727968021410⟩, ⟨0, 1833531159581656941580⟩)
  | .score3 => (⟨1409962658496660000000, 0⟩, ⟨1409963097701070000000, 0⟩)
  | .score4 => (⟨5407756962764036496732, 0⟩, ⟨5407758647284326407514, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1833531159581656941580, 0⟩, ⟨1833531730727968021410, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨104441678407160000000, 0⟩, ⟨104441710940820000000, 0⟩)

def priceD7Chunk026_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk034 compactSamplesD7Chunk034_checked ⟨0, by decide⟩]

theorem priceD7Chunk026_ledger : (compactLinkedCheck geometryD7Chunk026 priceD7Chunk026_scores priceD7Chunk026 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk026) 9330821018910720000000000000000 5872606657491000) = true := by decide +kernel

theorem priceD7Chunk026_checked : compactChargeCheck geometryD7Chunk026 priceD7Chunk026 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk026_ledger).1

theorem priceD7Chunk026_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk026) 9330821018910720000000000000000 5872606657491000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk026_ledger).2

end Goldbach.DS6.Finite
