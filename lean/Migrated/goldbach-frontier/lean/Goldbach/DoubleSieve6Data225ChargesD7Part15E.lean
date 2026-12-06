import Goldbach.DoubleSieve6Data225GeometryD7Part15E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part43

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk075 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 460641488244800000000⟩, ⟨0, 460641046890850000000⟩)
  | .score2 => (⟨0, 2866212773114857104960⟩, ⟨0, 2866210026913394065170⟩)
  | .score3 => (⟨2303205234454250000000, 0⟩, ⟨2303207441224000000000, 0⟩)
  | .score4 => (⟨9581331914339850560966, 0⟩, ⟨9581341094500227491008, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2866210026913394065170, 0⟩, ⟨2866212773114857104960, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨184256418756340000000, 0⟩, ⟨184256595297920000000, 0⟩)

def priceD7Chunk075_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk085 compactSamplesD7Chunk085_checked ⟨0, by decide⟩]

theorem priceD7Chunk075_ledger : (compactLinkedCheck geometryD7Chunk075 priceD7Chunk075_scores priceD7Chunk075 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk075) 9330821018910720000000000000000 10297695825585000) = true := by decide +kernel

theorem priceD7Chunk075_checked : compactChargeCheck geometryD7Chunk075 priceD7Chunk075 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk075_ledger).1

theorem priceD7Chunk075_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk075) 9330821018910720000000000000000 10297695825585000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk075_ledger).2

end Goldbach.DS6.Finite
