import Goldbach.DoubleSieve6Data225GeometryD6Part13B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part29

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk065 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 8116330636560240000000000⟩, ⟨0, 8116324721176561080000000⟩)
  | .score2 => (⟨0, 7515118855544131262160000⟩, ⟨0, 7515113378338554769039720⟩)
  | .score3 => (⟨2029081180294140270000000, 0⟩, ⟨2029082659140060000000000, 0⟩)
  | .score4 => (⟨9318739561072009897911516, 0⟩, ⟨9318746352806175467448000, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨7515113378338554769039720, 0⟩, ⟨7515118855544131262160000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1352720786862760180000000, 0⟩, ⟨1352721772760040000000000, 0⟩)

def priceD6Chunk065_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk058 compactSamplesD6Chunk058_checked ⟨1, by decide⟩]

theorem priceD6Chunk065_ledger : (compactLinkedCheck geometryD6Chunk065 priceD6Chunk065_scores priceD6Chunk065 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk065) 146932807680000000000000 18675842271300) = true := by decide +kernel

theorem priceD6Chunk065_checked : compactChargeCheck geometryD6Chunk065 priceD6Chunk065 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk065_ledger).1

theorem priceD6Chunk065_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk065) 146932807680000000000000 18675842271300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk065_ledger).2

end Goldbach.DS6.Finite
