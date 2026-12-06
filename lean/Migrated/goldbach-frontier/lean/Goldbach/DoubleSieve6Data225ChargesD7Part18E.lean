import Goldbach.DoubleSieve6Data225GeometryD7Part18E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part50

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk090 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 105252740000000⟩, ⟨0, 105252730000000⟩)
  | .score2 => (⟨0, 2853517664666740⟩, ⟨0, 2853517393555730⟩)
  | .score3 => (⟨2947076440000000, 0⟩, ⟨2947076720000000, 0⟩)
  | .score4 => (⟨10993060780328066, 0⟩, ⟨10993061824772308, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2853517393555730, 0⟩, ⟨2853517664666740, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨210505460000000, 0⟩, ⟨210505480000000, 0⟩)

def priceD7Chunk090_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk100 compactSamplesD7Chunk100_checked ⟨0, by decide⟩]

theorem priceD7Chunk090_ledger : (compactLinkedCheck geometryD7Chunk090 priceD7Chunk090_scores priceD7Chunk090 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk090) 9330821018910720000000000000000 11812500000) = true := by decide +kernel

theorem priceD7Chunk090_checked : compactChargeCheck geometryD7Chunk090 priceD7Chunk090 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk090_ledger).1

theorem priceD7Chunk090_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk090) 9330821018910720000000000000000 11812500000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk090_ledger).2

end Goldbach.DS6.Finite
