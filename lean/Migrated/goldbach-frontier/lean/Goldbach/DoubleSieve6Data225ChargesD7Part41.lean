import Goldbach.DoubleSieve6Data225GeometryD7Part41
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part110

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk201 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1518801650268770000000⟩, ⟨0, 1518801431659260000000⟩)
  | .score2 => (⟨0, 3085817224981993455430⟩, ⟨0, 3085816780823277020340⟩)
  | .score3 => (⟨1952744697847620000000, 0⟩, ⟨1952744978916990000000, 0⟩)
  | .score4 => (⟨19349216541751844834556, 0⟩, ⟨19349219326791850001762, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3085816780823277020340, 0⟩, ⟨3085817224981993455430, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨433943266188360000000, 0⟩, ⟨433943328648220000000, 0⟩)

def priceD7Chunk201_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk220 compactSamplesD7Chunk220_checked ⟨0, by decide⟩]

theorem priceD7Chunk201_ledger : (compactLinkedCheck geometryD7Chunk201 priceD7Chunk201_scores priceD7Chunk201 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk201) 9330821018910720000000000000000 23969955236439800) = true := by decide +kernel

theorem priceD7Chunk201_checked : compactChargeCheck geometryD7Chunk201 priceD7Chunk201 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk201_ledger).1

theorem priceD7Chunk201_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk201) 9330821018910720000000000000000 23969955236439800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk201_ledger).2

end Goldbach.DS6.Finite
