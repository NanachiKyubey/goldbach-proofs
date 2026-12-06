import Goldbach.DoubleSieve6Data225GeometryD7Part10B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part28

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk047 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨129953603949040000000, 0⟩, ⟨129953643193280000000, 0⟩)
  | .score2 => (⟨0, 880796586482744150320⟩, ⟨0, 880796320494105573260⟩)
  | .score3 => (⟨1072117232579580000000, 0⟩, ⟨1072117556344560000000, 0⟩)
  | .score4 => (⟨3393232334293082235692, 0⟩, ⟨3393233359003594727344, 0⟩)
  | .residual1 => (⟨129953603949040000000, 0⟩, ⟨129953643193280000000, 0⟩)
  | .residual2 => (⟨880796320494105573260, 0⟩, ⟨880796586482744150320, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨64976801974520000000, 0⟩, ⟨64976821596640000000, 0⟩)

def priceD7Chunk047_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk055 compactSamplesD7Chunk055_checked ⟨0, by decide⟩]

theorem priceD7Chunk047_ledger : (compactLinkedCheck geometryD7Chunk047 priceD7Chunk047_scores priceD7Chunk047 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk047) 9330821018910720000000000000000 3639820219938000) = true := by decide +kernel

theorem priceD7Chunk047_checked : compactChargeCheck geometryD7Chunk047 priceD7Chunk047 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk047_ledger).1

theorem priceD7Chunk047_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk047) 9330821018910720000000000000000 3639820219938000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk047_ledger).2

end Goldbach.DS6.Finite
