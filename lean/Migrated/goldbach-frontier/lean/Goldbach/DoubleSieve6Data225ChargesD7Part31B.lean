import Goldbach.DoubleSieve6Data225GeometryD7Part31B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part85

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk152 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 154829435210130000000⟩, ⟨0, 154829430552470000000⟩)
  | .score2 => (⟨0, 311682700613574624570⟩, ⟨0, 311682691237372706830⟩)
  | .score3 => (⟨81968522057190000000, 0⟩, ⟨81968524523010000000, 0⟩)
  | .score4 => (⟨789615489026966408742, 0⟩, ⟨789615512780592999618, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨311682691237372706830, 0⟩, ⟨311682700613574624570, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨18215227123820000000, 0⟩, ⟨18215227671780000000, 0⟩)

def priceD7Chunk152_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk170 compactSamplesD7Chunk170_checked ⟨0, by decide⟩]

theorem priceD7Chunk152_ledger : (compactLinkedCheck geometryD7Chunk152 priceD7Chunk152_scores priceD7Chunk152 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk152) 9330821018910720000000000000000 1017914953866300) = true := by decide +kernel

theorem priceD7Chunk152_checked : compactChargeCheck geometryD7Chunk152 priceD7Chunk152 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk152_ledger).1

theorem priceD7Chunk152_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk152) 9330821018910720000000000000000 1017914953866300 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk152_ledger).2

end Goldbach.DS6.Finite
