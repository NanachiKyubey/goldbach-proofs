import Goldbach.DoubleSieve6Data225GeometryD7Part38E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part105

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk190 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 596884709152820000000⟩, ⟨0, 596884663782860000000⟩)
  | .score2 => (⟨0, 5040356934293026574954⟩, ⟨0, 5040356551169135163542⟩)
  | .score3 => (⟨5073519642154310000000, 0⟩, ⟨5073520027798970000000, 0⟩)
  | .score4 => (⟨26568468257363030037418, 0⟩, ⟨26568470276865984692566, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨5040356551169135163542, 0⟩, ⟨5040356934293026574954, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨596884663782860000000, 0⟩, ⟨596884709152820000000, 0⟩)

def priceD7Chunk190_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk209 compactSamplesD7Chunk209_checked ⟨0, by decide⟩]

theorem priceD7Chunk190_ledger : (compactLinkedCheck geometryD7Chunk190 priceD7Chunk190_scores priceD7Chunk190 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk190) 9330821018910720000000000000000 33089144925765600) = true := by decide +kernel

theorem priceD7Chunk190_checked : compactChargeCheck geometryD7Chunk190 priceD7Chunk190 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk190_ledger).1

theorem priceD7Chunk190_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk190) 9330821018910720000000000000000 33089144925765600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk190_ledger).2

end Goldbach.DS6.Finite
