import Goldbach.DoubleSieve6Data225GeometryD7Part32B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part88

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk157 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 87972875319780000000⟩, ⟨0, 87972844257030000000⟩)
  | .score2 => (⟨0, 1837654783026120854532⟩, ⟨0, 1837654134160082272182⟩)
  | .score3 => (⟨1759456885140600000000, 0⟩, ⟨1759457506395600000000, 0⟩)
  | .score4 => (⟨7788038930876574409830, 0⟩, ⟨7788041680792282412580, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1837654134160082272182, 0⟩, ⟨1837654783026120854532, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨175945688514060000000, 0⟩, ⟨175945750639560000000, 0⟩)

def priceD7Chunk157_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk176 compactSamplesD7Chunk176_checked ⟨0, by decide⟩]

theorem priceD7Chunk157_ledger : (compactLinkedCheck geometryD7Chunk157 priceD7Chunk157_scores priceD7Chunk157 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk157) 9330821018910720000000000000000 9791665155027000) = true := by decide +kernel

theorem priceD7Chunk157_checked : compactChargeCheck geometryD7Chunk157 priceD7Chunk157 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk157_ledger).1

theorem priceD7Chunk157_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk157) 9330821018910720000000000000000 9791665155027000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk157_ledger).2

end Goldbach.DS6.Finite
