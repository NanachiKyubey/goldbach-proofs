import Goldbach.DoubleSieve6Data225GeometryD6Part39C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part82

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk193 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 614949470096557490000000⟩, ⟨0, 614948881591922590000000⟩)
  | .score2 => (⟨0, 353696319528439611321956⟩, ⟨0, 353695981042216740238396⟩)
  | .score3 => (⟨192925134499827623592764, 0⟩, ⟨192925319128728074536804, 0⟩)
  | .score4 => (⟨369773067143394196825130, 0⟩, ⟨369773421015350694639430, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨353695981042216740238396, 0⟩, ⟨353696319528439611321956, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨72346927246108540000000, 0⟩, ⟨72346996481947940000000, 0⟩)

def priceD6Chunk193_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk163 compactSamplesD6Chunk163_checked ⟨0, by decide⟩]

theorem priceD6Chunk193_ledger : (compactLinkedCheck geometryD6Chunk193 priceD6Chunk193_scores priceD6Chunk193 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk193) 146932807680000000000000 1074068553600) = true := by decide +kernel

theorem priceD6Chunk193_checked : compactChargeCheck geometryD6Chunk193 priceD6Chunk193 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk193_ledger).1

theorem priceD6Chunk193_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk193) 146932807680000000000000 1074068553600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk193_ledger).2

end Goldbach.DS6.Finite
