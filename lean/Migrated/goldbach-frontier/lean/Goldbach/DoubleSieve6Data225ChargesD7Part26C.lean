import Goldbach.DoubleSieve6Data225GeometryD7Part26C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part73

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk128 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 160906318638769140138⟩, ⟨0, 160906313775962210400⟩)
  | .score3 => (⟨146208199788000000000, 0⟩, ⟨146208204206610000000, 0⟩)
  | .score4 => (⟨613621220146979066400, 0⟩, ⟨613621238691444174958, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨160906313775962210400, 0⟩, ⟨160906318638769140138, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨13924590456000000000, 0⟩, ⟨13924590876820000000, 0⟩)

def priceD7Chunk128_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk146 compactSamplesD7Chunk146_checked ⟨0, by decide⟩]

theorem priceD7Chunk128_ledger : (compactLinkedCheck geometryD7Chunk128 priceD7Chunk128_scores priceD7Chunk128 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk128) 9330821018910720000000000000000 779187345930000) = true := by decide +kernel

theorem priceD7Chunk128_checked : compactChargeCheck geometryD7Chunk128 priceD7Chunk128 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk128_ledger).1

theorem priceD7Chunk128_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk128) 9330821018910720000000000000000 779187345930000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk128_ledger).2

end Goldbach.DS6.Finite
