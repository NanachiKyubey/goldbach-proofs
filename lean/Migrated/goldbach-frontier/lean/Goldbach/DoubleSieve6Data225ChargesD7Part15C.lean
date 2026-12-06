import Goldbach.DoubleSieve6Data225GeometryD7Part15C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part42

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk073 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 150839264421040000000⟩, ⟨0, 150839258151660000000⟩)
  | .score2 => (⟨0, 453806900425923228080⟩, ⟨0, 453806881564203659820⟩)
  | .score3 => (⟨220457377298580000000, 0⟩, ⟨220457386461520000000, 0⟩)
  | .score4 => (⟨1196400036434485081620, 0⟩, ⟨1196400086160839827280, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨453806881564203659820, 0⟩, ⟨453806900425923228080, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨23206039715640000000, 0⟩, ⟨23206040680160000000, 0⟩)

def priceD7Chunk073_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk083 compactSamplesD7Chunk083_checked ⟨0, by decide⟩]

theorem priceD7Chunk073_ledger : (compactLinkedCheck geometryD7Chunk073 priceD7Chunk073_scores priceD7Chunk073 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk073) 9330821018910720000000000000000 1301474057121000) = true := by decide +kernel

theorem priceD7Chunk073_checked : compactChargeCheck geometryD7Chunk073 priceD7Chunk073 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk073_ledger).1

theorem priceD7Chunk073_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk073) 9330821018910720000000000000000 1301474057121000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk073_ledger).2

end Goldbach.DS6.Finite
