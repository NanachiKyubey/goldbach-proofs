import Goldbach.DoubleSieve6Data225GeometryD7Part11C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part31

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk053 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨107166941735720000000, 0⟩, ⟨107166959979600000000, 0⟩)
  | .score2 => (⟨0, 726353568967473384900⟩, ⟨0, 726353445314555056930⟩)
  | .score3 => (⟨884127269319690000000, 0⟩, ⟨884127419831700000000, 0⟩)
  | .score4 => (⟨2798247380715555993106, 0⟩, ⟨2798247857083441436580, 0⟩)
  | .residual1 => (⟨107166941735720000000, 0⟩, ⟨107166959979600000000, 0⟩)
  | .residual2 => (⟨726353445314555056930, 0⟩, ⟨726353568967473384900, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨53583470867860000000, 0⟩, ⟨53583479989800000000, 0⟩)

def priceD7Chunk053_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk061 compactSamplesD7Chunk061_checked ⟨0, by decide⟩]

theorem priceD7Chunk053_ledger : (compactLinkedCheck geometryD7Chunk053 priceD7Chunk053_scores priceD7Chunk053 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk053) 9330821018910720000000000000000 3001854112929000) = true := by decide +kernel

theorem priceD7Chunk053_checked : compactChargeCheck geometryD7Chunk053 priceD7Chunk053 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk053_ledger).1

theorem priceD7Chunk053_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk053) 9330821018910720000000000000000 3001854112929000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk053_ledger).2

end Goldbach.DS6.Finite
