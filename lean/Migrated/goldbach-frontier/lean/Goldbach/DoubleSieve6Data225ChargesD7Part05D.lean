import Goldbach.DoubleSieve6Data225GeometryD7Part05D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part16

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk024 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 4155841541270660126130⟩, ⟨0, 4155840808694142658020⟩)
  | .score3 => (⟨4007419225080600000000, 0⟩, ⟨4007419931493900000000, 0⟩)
  | .score4 => (⟨13892383948617135112396, 0⟩, ⟨13892386397516099460774, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4155840808694142658020, 0⟩, ⟨4155841541270660126130, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨267161281672040000000, 0⟩, ⟨267161328766260000000, 0⟩)

def priceD7Chunk024_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk032 compactSamplesD7Chunk032_checked ⟨0, by decide⟩]

theorem priceD7Chunk024_ledger : (compactLinkedCheck geometryD7Chunk024 priceD7Chunk024_scores priceD7Chunk024 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk024) 9330821018910720000000000000000 14969094994885500) = true := by decide +kernel

theorem priceD7Chunk024_checked : compactChargeCheck geometryD7Chunk024 priceD7Chunk024 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk024_ledger).1

theorem priceD7Chunk024_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk024) 9330821018910720000000000000000 14969094994885500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk024_ledger).2

end Goldbach.DS6.Finite
