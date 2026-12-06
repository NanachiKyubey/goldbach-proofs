import Goldbach.DoubleSieve6Data225GeometryD7Part29D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part81

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk144 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨281070163844880000000, 0⟩, ⟨281070197352400000000, 0⟩)
  | .score2 => (⟨0, 499680026837233607650⟩, ⟨0, 499679967268347789930⟩)
  | .score3 => (⟨843210491534640000000, 0⟩, ⟨843210592057200000000, 0⟩)
  | .score4 => (⟨3133178855055438934062, 0⟩, ⟨3133179228574462487510, 0⟩)
  | .residual1 => (⟨281070163844880000000, 0⟩, ⟨281070197352400000000, 0⟩)
  | .residual2 => (⟨499679967268347789930, 0⟩, ⟨499680026837233607650, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨70267540961220000000, 0⟩, ⟨70267549338100000000, 0⟩)

def priceD7Chunk144_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk162 compactSamplesD7Chunk162_checked ⟨0, by decide⟩]

theorem priceD7Chunk144_ledger : (compactLinkedCheck geometryD7Chunk144 priceD7Chunk144_scores priceD7Chunk144 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk144) 9330821018910720000000000000000 3940039615380400) = true := by decide +kernel

theorem priceD7Chunk144_checked : compactChargeCheck geometryD7Chunk144 priceD7Chunk144 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk144_ledger).1

theorem priceD7Chunk144_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk144) 9330821018910720000000000000000 3940039615380400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk144_ledger).2

end Goldbach.DS6.Finite
