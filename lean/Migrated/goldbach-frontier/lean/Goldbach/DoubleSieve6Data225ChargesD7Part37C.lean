import Goldbach.DoubleSieve6Data225GeometryD7Part37C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part102

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk185 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1162399735907000000000⟩, ⟨0, 1162399398684800000000⟩)
  | .score2 => (⟨0, 2686433862883979233260⟩, ⟨0, 2686433083526319891264⟩)
  | .score3 => (⟨1278639338553280000000, 0⟩, ⟨1278639709497700000000, 0⟩)
  | .score4 => (⟨10244795918026269452224, 0⟩, ⟨10244798890130885074660, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2686433083526319891264, 0⟩, ⟨2686433862883979233260, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨232479879736960000000, 0⟩, ⟨232479947181400000000, 0⟩)

def priceD7Chunk185_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk204 compactSamplesD7Chunk204_checked ⟨0, by decide⟩]

theorem priceD7Chunk185_ledger : (compactLinkedCheck geometryD7Chunk185 priceD7Chunk185_scores priceD7Chunk185 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk185) 9330821018910720000000000000000 12904161705802080) = true := by decide +kernel

theorem priceD7Chunk185_checked : compactChargeCheck geometryD7Chunk185 priceD7Chunk185 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk185_ledger).1

theorem priceD7Chunk185_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk185) 9330821018910720000000000000000 12904161705802080 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk185_ledger).2

end Goldbach.DS6.Finite
