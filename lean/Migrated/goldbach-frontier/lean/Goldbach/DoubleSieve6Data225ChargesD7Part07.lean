import Goldbach.DoubleSieve6Data225GeometryD7Part07
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part20

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk031 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 538592115044160000000⟩, ⟨0, 538591335116040000000⟩)
  | .score2 => (⟨0, 1934941589122700101680⟩, ⟨0, 1934938787159370596670⟩)
  | .score3 => (⟨942534836453070000000, 0⟩, ⟨942536201327280000000, 0⟩)
  | .score4 => (⟨4607947188681720722622, 0⟩, ⟨4607953861398776509488, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1934938787159370596670, 0⟩, ⟨1934941589122700101680, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨89765222519340000000, 0⟩, ⟨89765352507360000000, 0⟩)

def priceD7Chunk031_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk039 compactSamplesD7Chunk039_checked ⟨0, by decide⟩]

theorem priceD7Chunk031_ledger : (compactLinkedCheck geometryD7Chunk031 priceD7Chunk031_scores priceD7Chunk031 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk031) 9330821018910720000000000000000 5046911413125120) = true := by decide +kernel

theorem priceD7Chunk031_checked : compactChargeCheck geometryD7Chunk031 priceD7Chunk031 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk031_ledger).1

theorem priceD7Chunk031_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk031) 9330821018910720000000000000000 5046911413125120 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk031_ledger).2

end Goldbach.DS6.Finite
