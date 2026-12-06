import Goldbach.DoubleSieve6Data225GeometryD6Part50B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part108

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk249 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 9454439560780849680000000⟩, ⟨0, 9454433889303948420000000⟩)
  | .score2 => (⟨0, 3735085809886722817699184⟩, ⟨0, 3735083569304109875701596⟩)
  | .score3 => (⟨3151477753002785266578924, 0⟩, ⟨3151479643494959653758896, 0⟩)
  | .score4 => (⟨4201969882123563463026234, 0⟩, ⟨4201972402779522908156136, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3735083569304109875701596, 0⟩, ⟨3735085809886722817699184, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1050492654367105380000000, 0⟩, ⟨1050493284531205520000000, 0⟩)

def priceD6Chunk249_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk215 compactSamplesD6Chunk215_checked ⟨1, by decide⟩]

theorem priceD6Chunk249_ledger : (compactLinkedCheck geometryD6Chunk249 priceD6Chunk249_scores priceD6Chunk249 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk249) 146932807680000000000000 15711540803550) = true := by decide +kernel

theorem priceD6Chunk249_checked : compactChargeCheck geometryD6Chunk249 priceD6Chunk249 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk249_ledger).1

theorem priceD6Chunk249_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk249) 146932807680000000000000 15711540803550 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk249_ledger).2

end Goldbach.DS6.Finite
