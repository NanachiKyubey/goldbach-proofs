import Goldbach.DoubleSieve6Data225GeometryD7Part08D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part24

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk039 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 321376887462320000000⟩, ⟨0, 321376858913120000000⟩)
  | .score2 => (⟨0, 1571175488075553901790⟩, ⟨0, 1571175348501723318140⟩)
  | .score3 => (⟨964130576739360000000, 0⟩, ⟨964130662386960000000, 0⟩)
  | .score4 => (⟨4142189818085609676740, 0⟩, ⟨4142190186053004573890, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1571175348501723318140, 0⟩, ⟨1571175488075553901790, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨80344214728280000000, 0⟩, ⟨80344221865580000000, 0⟩)

def priceD7Chunk039_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk047 compactSamplesD7Chunk047_checked ⟨0, by decide⟩]

theorem priceD7Chunk039_ledger : (compactLinkedCheck geometryD7Chunk039 priceD7Chunk039_scores priceD7Chunk039 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk039) 9330821018910720000000000000000 4520253377573640) = true := by decide +kernel

theorem priceD7Chunk039_checked : compactChargeCheck geometryD7Chunk039 priceD7Chunk039 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk039_ledger).1

theorem priceD7Chunk039_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk039) 9330821018910720000000000000000 4520253377573640 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk039_ledger).2

end Goldbach.DS6.Finite
