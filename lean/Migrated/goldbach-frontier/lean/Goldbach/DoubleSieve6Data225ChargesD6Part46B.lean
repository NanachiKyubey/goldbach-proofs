import Goldbach.DoubleSieve6Data225GeometryD6Part46B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part99

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk230 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 465558204865001120000000⟩, ⟨0, 465557540695131520000000⟩)
  | .score2 => (⟨0, 193987339495474331864584⟩, ⟨0, 193987062757857497982148⟩)
  | .score3 => (⟨174605808899052742621712, 0⟩, ⟨174606057964005618374972, 0⟩)
  | .score4 => (⟨197020841207252152537192, 0⟩, ⟨197021122261217306859234, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨193987062757857497982148, 0⟩, ⟨193987339495474331864584, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨58194692586891440000000, 0⟩, ⟨58194775608125140000000, 0⟩)

def priceD6Chunk230_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk198 compactSamplesD6Chunk198_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk198 compactSamplesD6Chunk198_checked ⟨1, by decide⟩]

theorem priceD6Chunk230_ledger : (compactLinkedCheck geometryD6Chunk230 priceD6Chunk230_scores priceD6Chunk230 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk230) 146932807680000000000000 829823413500) = true := by decide +kernel

theorem priceD6Chunk230_checked : compactChargeCheck geometryD6Chunk230 priceD6Chunk230 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk230_ledger).1

theorem priceD6Chunk230_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk230) 146932807680000000000000 829823413500 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk230_ledger).2

end Goldbach.DS6.Finite
