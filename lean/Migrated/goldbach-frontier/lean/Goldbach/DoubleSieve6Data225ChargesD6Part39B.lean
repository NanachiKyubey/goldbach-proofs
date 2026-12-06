import Goldbach.DoubleSieve6Data225GeometryD6Part39B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part81

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk192 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2103650493522396510000000⟩, ⟨0, 2103650010234979650000000⟩)
  | .score2 => (⟨0, 1209942399033579519475644⟩, ⟨0, 1209942121064430947075460⟩)
  | .score3 => (⟨577472543579602216725570, 0⟩, ⟨577472676246734361480798, 0⟩)
  | .score4 => (⟨1319936857093122519552930, 0⟩, ⟨1319937160332193172559102, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1209942121064430947075460, 0⟩, ⟨1209942399033579519475644, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨247488236498232900000000, 0⟩, ⟨247488293355576060000000, 0⟩)

def priceD6Chunk192_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk162 compactSamplesD6Chunk162_checked ⟨1, by decide⟩]

theorem priceD6Chunk192_ledger : (compactLinkedCheck geometryD6Chunk192 priceD6Chunk192_scores priceD6Chunk192 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk192) 146932807680000000000000 3682723968000) = true := by decide +kernel

theorem priceD6Chunk192_checked : compactChargeCheck geometryD6Chunk192 priceD6Chunk192 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk192_ledger).1

theorem priceD6Chunk192_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk192) 146932807680000000000000 3682723968000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk192_ledger).2

end Goldbach.DS6.Finite
