import Goldbach.DoubleSieve6Data225GeometryD7Part07B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part20

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk032 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 389651535947400000000⟩, ⟨0, 389651495013720000000⟩)
  | .score2 => (⟨0, 1399858893419457673950⟩, ⟨0, 1399858746361456608810⟩)
  | .score3 => (⟨681890116274010000000, 0⟩, ⟨681890187907950000000, 0⟩)
  | .score4 => (⟨3333684361311271115946, 0⟩, ⟨3333684711521575999070, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1399858746361456608810, 0⟩, ⟨1399858893419457673950, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨64941915835620000000, 0⟩, ⟨64941922657900000000, 0⟩)

def priceD7Chunk032_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk040 compactSamplesD7Chunk040_checked ⟨0, by decide⟩]

theorem priceD7Chunk032_ledger : (compactLinkedCheck geometryD7Chunk032 priceD7Chunk032_scores priceD7Chunk032 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk032) 9330821018910720000000000000000 3656760325558200) = true := by decide +kernel

theorem priceD7Chunk032_checked : compactChargeCheck geometryD7Chunk032 priceD7Chunk032 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk032_ledger).1

theorem priceD7Chunk032_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk032) 9330821018910720000000000000000 3656760325558200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk032_ledger).2

end Goldbach.DS6.Finite
