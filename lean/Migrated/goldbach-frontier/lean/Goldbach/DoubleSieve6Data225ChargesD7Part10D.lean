import Goldbach.DoubleSieve6Data225GeometryD7Part10D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part29

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk049 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 143512164145600000000⟩, ⟨0, 143512149782280000000⟩)
  | .score2 => (⟨0, 1259717522511185076400⟩, ⟨0, 1259717396433190272570⟩)
  | .score3 => (⟨968707011030390000000, 0⟩, ⟨968707107982800000000, 0⟩)
  | .score4 => (⟨3715369376777249708178, 0⟩, ⟨3715369748627572888560, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1259717396433190272570, 0⟩, ⟨1259717522511185076400, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨71756074891140000000, 0⟩, ⟨71756082072800000000, 0⟩)

def priceD7Chunk049_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk057 compactSamplesD7Chunk057_checked ⟨0, by decide⟩]

theorem priceD7Chunk049_ledger : (compactLinkedCheck geometryD7Chunk049 priceD7Chunk049_scores priceD7Chunk049 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk049) 9330821018910720000000000000000 4034842415683380) = true := by decide +kernel

theorem priceD7Chunk049_checked : compactChargeCheck geometryD7Chunk049 priceD7Chunk049 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk049_ledger).1

theorem priceD7Chunk049_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk049) 9330821018910720000000000000000 4034842415683380 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk049_ledger).2

end Goldbach.DS6.Finite
