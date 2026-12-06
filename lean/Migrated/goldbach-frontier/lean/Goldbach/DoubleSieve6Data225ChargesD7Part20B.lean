import Goldbach.DoubleSieve6Data225GeometryD7Part20B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part54

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk097 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 90351187230060000000⟩, ⟨0, 90351150129540000000⟩)
  | .score2 => (⟨0, 408253360410677816010⟩, ⟨0, 408253192771353670590⟩)
  | .score3 => (⟨346346075496570000000, 0⟩, ⟨346346217715230000000, 0⟩)
  | .score4 => (⟨1572778975181260118478, 0⟩, ⟨1572779621005001605242, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨408253192771353670590, 0⟩, ⟨408253360410677816010, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨30117050043180000000, 0⟩, ⟨30117062410020000000, 0⟩)

def priceD7Chunk097_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk107 compactSamplesD7Chunk107_checked ⟨0, by decide⟩]

theorem priceD7Chunk097_ledger : (compactLinkedCheck geometryD7Chunk097 priceD7Chunk097_scores priceD7Chunk097 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk097) 9330821018910720000000000000000 1677825848916000) = true := by decide +kernel

theorem priceD7Chunk097_checked : compactChargeCheck geometryD7Chunk097 priceD7Chunk097 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk097_ledger).1

theorem priceD7Chunk097_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk097) 9330821018910720000000000000000 1677825848916000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk097_ledger).2

end Goldbach.DS6.Finite
