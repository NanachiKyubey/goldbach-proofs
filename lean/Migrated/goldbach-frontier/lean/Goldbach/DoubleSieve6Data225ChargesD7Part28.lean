import Goldbach.DoubleSieve6Data225GeometryD7Part28
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part77

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk136 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨414502820800000000, 0⟩, ⟨414502875280000000, 0⟩)
  | .score2 => (⟨0, 2072513402318243092⟩, ⟨0, 2072513129918371120⟩)
  | .score3 => (⟨2487016924800000000, 0⟩, ⟨2487017251680000000, 0⟩)
  | .score4 => (⟨9179097423381350640, 0⟩, ⟨9179098629832073124, 0⟩)
  | .residual1 => (⟨414502820800000000, 0⟩, ⟨414502875280000000, 0⟩)
  | .residual2 => (⟨2072513129918371120, 0⟩, ⟨2072513402318243092, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨207251410400000000, 0⟩, ⟨207251437640000000, 0⟩)

def priceD7Chunk136_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk154 compactSamplesD7Chunk154_checked ⟨0, by decide⟩]

theorem priceD7Chunk136_ledger : (compactLinkedCheck geometryD7Chunk136 priceD7Chunk136_scores priceD7Chunk136 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk136) 9330821018910720000000000000000 11601091309500) = true := by decide +kernel

theorem priceD7Chunk136_checked : compactChargeCheck geometryD7Chunk136 priceD7Chunk136 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk136_ledger).1

theorem priceD7Chunk136_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk136) 9330821018910720000000000000000 11601091309500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk136_ledger).2

end Goldbach.DS6.Finite
