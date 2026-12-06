import Goldbach.DoubleSieve6Data225GeometryD6Part54
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part113

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk266 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2569684725879390000000000⟩, ⟨0, 2569682029277329400000000⟩)
  | .score2 => (⟨0, 913665331977631380793800⟩, ⟨0, 913664373186153151295348⟩)
  | .score3 => (⟨513936354461825294453412, 0⟩, ⟨513936893782183482412200, 0⟩)
  | .score4 => (⟨1027872631833189710586942, 0⟩, ⟨1027873710473825188442700, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨913664373186153151295348, 0⟩, ⟨913665331977631380793800, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨256968202927732940000000, 0⟩, ⟨256968472587939000000000, 0⟩)

def priceD6Chunk266_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk225 compactSamplesD6Chunk225_checked ⟨0, by decide⟩]

theorem priceD6Chunk266_ledger : (compactLinkedCheck geometryD6Chunk266 priceD6Chunk266_scores priceD6Chunk266 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk266) 146932807680000000000000 3920026599450) = true := by decide +kernel

theorem priceD6Chunk266_checked : compactChargeCheck geometryD6Chunk266 priceD6Chunk266 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk266_ledger).1

theorem priceD6Chunk266_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk266) 146932807680000000000000 3920026599450 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk266_ledger).2

end Goldbach.DS6.Finite
