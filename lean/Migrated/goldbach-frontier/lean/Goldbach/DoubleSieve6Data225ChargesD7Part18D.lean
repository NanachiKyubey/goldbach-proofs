import Goldbach.DoubleSieve6Data225GeometryD7Part18D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part50

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk089 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨228514918118010000000, 0⟩, ⟨228515062402380000000, 0⟩)
  | .score2 => (⟨0, 1760411562400902273460⟩, ⟨0, 1760410450877353009670⟩)
  | .score3 => (⟨2361320820552770000000, 0⟩, ⟨2361322311491260000000, 0⟩)
  | .score4 => (⟨7989557073206570061162, 0⟩, ⟨7989562117814678715756, 0⟩)
  | .residual1 => (⟨228514918118010000000, 0⟩, ⟨228515062402380000000, 0⟩)
  | .residual2 => (⟨1760410450877353009670, 0⟩, ⟨1760411562400902273460, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨152343278745340000000, 0⟩, ⟨152343374934920000000, 0⟩)

def priceD7Chunk089_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk099 compactSamplesD7Chunk099_checked ⟨0, by decide⟩]

theorem priceD7Chunk089_ledger : (compactLinkedCheck geometryD7Chunk089 priceD7Chunk089_scores priceD7Chunk089 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk089) 9330821018910720000000000000000 8503716663792000) = true := by decide +kernel

theorem priceD7Chunk089_checked : compactChargeCheck geometryD7Chunk089 priceD7Chunk089 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk089_ledger).1

theorem priceD7Chunk089_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk089) 9330821018910720000000000000000 8503716663792000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk089_ledger).2

end Goldbach.DS6.Finite
