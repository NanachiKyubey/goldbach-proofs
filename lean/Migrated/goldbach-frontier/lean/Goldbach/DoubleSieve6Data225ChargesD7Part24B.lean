import Goldbach.DoubleSieve6Data225GeometryD7Part24B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part67

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk117 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 394194185810283078918⟩, ⟨0, 394194158213778641574⟩)
  | .score3 => (⟨358186182300030000000, 0⟩, ⟨358186207375710000000, 0⟩)
  | .score4 => (⟨1503271653309638418434, 0⟩, ⟨1503271758549764347938, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨394194158213778641574, 0⟩, ⟨394194185810283078918, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨34112969742860000000, 0⟩, ⟨34112972131020000000, 0⟩)

def priceD7Chunk117_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk133 compactSamplesD7Chunk133_checked ⟨0, by decide⟩]

theorem priceD7Chunk117_ledger : (compactLinkedCheck geometryD7Chunk117 priceD7Chunk117_scores priceD7Chunk117 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk117) 9330821018910720000000000000000 1908266836467600) = true := by decide +kernel

theorem priceD7Chunk117_checked : compactChargeCheck geometryD7Chunk117 priceD7Chunk117 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk117_ledger).1

theorem priceD7Chunk117_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk117) 9330821018910720000000000000000 1908266836467600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk117_ledger).2

end Goldbach.DS6.Finite
