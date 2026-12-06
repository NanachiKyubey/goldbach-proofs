import Goldbach.DoubleSieve6Data225GeometryD7Part33E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part92

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk165 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 536849147981500000000⟩, ⟨0, 536848944802250000000⟩)
  | .score2 => (⟨0, 2385995223062682611900⟩, ⟨0, 2385994320044168475850⟩)
  | .score3 => (⟨1610546834406750000000, 0⟩, ⟨1610547443944500000000, 0⟩)
  | .score4 => (⟨9468564927832623280950, 0⟩, ⟨9468568511365643583300, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2385994320044168475850, 0⟩, ⟨2385995223062682611900, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨214739577920900000000, 0⟩, ⟨214739659192600000000, 0⟩)

def priceD7Chunk165_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk184 compactSamplesD7Chunk184_checked ⟨0, by decide⟩]

theorem priceD7Chunk165_ledger : (compactLinkedCheck geometryD7Chunk165 priceD7Chunk165_scores priceD7Chunk165 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk165) 9330821018910720000000000000000 11987752542936660) = true := by decide +kernel

theorem priceD7Chunk165_checked : compactChargeCheck geometryD7Chunk165 priceD7Chunk165 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk165_ledger).1

theorem priceD7Chunk165_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk165) 9330821018910720000000000000000 11987752542936660 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk165_ledger).2

end Goldbach.DS6.Finite
