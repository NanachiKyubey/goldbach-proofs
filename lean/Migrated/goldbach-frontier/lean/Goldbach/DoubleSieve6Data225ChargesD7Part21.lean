import Goldbach.DoubleSieve6Data225GeometryD7Part21
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part56

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk101 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3228073447820000000⟩, ⟨0, 3228073351940000000⟩)
  | .score2 => (⟨0, 37302165743993124910⟩, ⟨0, 37302164636046942970⟩)
  | .score3 => (⟨41964953575220000000, 0⟩, ⟨41964954821660000000, 0⟩)
  | .score4 => (⟨169294480821398107542, 0⟩, ⟨169294485849770468226, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨37302164636046942970, 0⟩, ⟨37302165743993124910, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3228073351940000000, 0⟩, ⟨3228073447820000000, 0⟩)

def priceD7Chunk101_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk111 compactSamplesD7Chunk111_checked ⟨0, by decide⟩]

theorem priceD7Chunk101_ledger : (compactLinkedCheck geometryD7Chunk101 priceD7Chunk101_scores priceD7Chunk101 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk101) 9330821018910720000000000000000 179308370304000) = true := by decide +kernel

theorem priceD7Chunk101_checked : compactChargeCheck geometryD7Chunk101 priceD7Chunk101 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk101_ledger).1

theorem priceD7Chunk101_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk101) 9330821018910720000000000000000 179308370304000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk101_ledger).2

end Goldbach.DS6.Finite
