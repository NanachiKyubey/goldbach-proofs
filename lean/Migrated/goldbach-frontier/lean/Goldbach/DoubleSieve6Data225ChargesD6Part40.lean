import Goldbach.DoubleSieve6Data225GeometryD6Part40
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part82

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk196 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 44865310767349698180000000⟩, ⟨0, 44865289835641019340000000⟩)
  | .score2 => (⟨0, 23263487160575125858567704⟩, ⟨0, 23263476307099962738500552⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨26586830278901337585148342, 0⟩, ⟨26586842682873052254314034, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨23263476307099962738500552, 0⟩, ⟨23263487160575125858567704, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨4985032203960113260000000, 0⟩, ⟨4985034529705522020000000, 0⟩)

def priceD6Chunk196_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk164 compactSamplesD6Chunk164_checked ⟨1, by decide⟩]

theorem priceD6Chunk196_ledger : (compactLinkedCheck geometryD6Chunk196 priceD6Chunk196_scores priceD6Chunk196 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk196) 146932807680000000000000 71683729201200) = true := by decide +kernel

theorem priceD6Chunk196_checked : compactChargeCheck geometryD6Chunk196 priceD6Chunk196 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk196_ledger).1

theorem priceD6Chunk196_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk196) 146932807680000000000000 71683729201200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk196_ledger).2

end Goldbach.DS6.Finite
