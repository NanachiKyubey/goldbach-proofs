import Goldbach.DoubleSieve6Data225GeometryD7Part15B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part41

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk072 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 165062368992270000000⟩, ⟨0, 165062276969770000000⟩)
  | .score2 => (⟨0, 4475022557048700189270⟩, ⟨0, 4475020062217408416770⟩)
  | .score3 => (⟨4621743755153560000000, 0⟩, ⟨4621746331783560000000, 0⟩)
  | .score4 => (⟨17239834475248548456434, 0⟩, ⟨17239844086485574400934, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4475020062217408416770, 0⟩, ⟨4475022557048700189270, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨330124553939540000000, 0⟩, ⟨330124737984540000000, 0⟩)

def priceD7Chunk072_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk082 compactSamplesD7Chunk082_checked ⟨0, by decide⟩]

theorem priceD7Chunk072_ledger : (compactLinkedCheck geometryD7Chunk072 priceD7Chunk072_scores priceD7Chunk072 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk072) 9330821018910720000000000000000 18425379653604000) = true := by decide +kernel

theorem priceD7Chunk072_checked : compactChargeCheck geometryD7Chunk072 priceD7Chunk072 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk072_ledger).1

theorem priceD7Chunk072_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk072) 9330821018910720000000000000000 18425379653604000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk072_ledger).2

end Goldbach.DS6.Finite
