import Goldbach.DoubleSieve6Data225GeometryD7Part40
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part108

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk196 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨541233020190780000000, 0⟩, ⟨541233110290520000000, 0⟩)
  | .score2 => (⟨0, 3006848092984297647468⟩, ⟨0, 3006847592430606000702⟩)
  | .score3 => (⟨4600480671621630000000, 0⟩, ⟨4600481437469420000000, 0⟩)
  | .score4 => (⟨24253463105416023836454, 0⟩, ⟨24253467142920459776636, 0⟩)
  | .residual1 => (⟨541233020190780000000, 0⟩, ⟨541233110290520000000, 0⟩)
  | .residual2 => (⟨3006847592430606000702, 0⟩, ⟨3006848092984297647468, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨541233020190780000000, 0⟩, ⟨541233110290520000000, 0⟩)

def priceD7Chunk196_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk215 compactSamplesD7Chunk215_checked ⟨0, by decide⟩]

theorem priceD7Chunk196_ledger : (compactLinkedCheck geometryD7Chunk196 priceD7Chunk196_scores priceD7Chunk196 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk196) 9330821018910720000000000000000 30000583674927600) = true := by decide +kernel

theorem priceD7Chunk196_checked : compactChargeCheck geometryD7Chunk196 priceD7Chunk196 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk196_ledger).1

theorem priceD7Chunk196_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk196) 9330821018910720000000000000000 30000583674927600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk196_ledger).2

end Goldbach.DS6.Finite
