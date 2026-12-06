import Goldbach.DoubleSieve6Data225GeometryD6Part56B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part117

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk279 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1373039956566172400000000⟩, ⟨0, 1373038593534292400000000⟩)
  | .score2 => (⟨0, 305119822532043619690040⟩, ⟨0, 305119519636236879142040⟩)
  | .score3 => (⟨457679485410144348856920, 0⟩, ⟨457679939754058914460920, 0⟩)
  | .score4 => (⟨427167547176906596285640, 0⟩, ⟨427167971231254118153640, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨305119519636236879142040, 0⟩, ⟨305119822532043619690040, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨137303859353429240000000, 0⟩, ⟨137303995656617240000000, 0⟩)

def priceD6Chunk279_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk234 compactSamplesD6Chunk234_checked ⟨0, by decide⟩]

theorem priceD6Chunk279_ledger : (compactLinkedCheck geometryD6Chunk279 priceD6Chunk279_scores priceD6Chunk279 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk279) 146932807680000000000000 2086825978350) = true := by decide +kernel

theorem priceD6Chunk279_checked : compactChargeCheck geometryD6Chunk279 priceD6Chunk279 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk279_ledger).1

theorem priceD6Chunk279_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk279) 146932807680000000000000 2086825978350 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk279_ledger).2

end Goldbach.DS6.Finite
