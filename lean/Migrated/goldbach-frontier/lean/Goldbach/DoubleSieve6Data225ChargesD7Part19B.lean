import Goldbach.DoubleSieve6Data225GeometryD7Part19B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part53

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk095 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 246158780000000⟩, ⟨0, 246158500000000⟩)
  | .score2 => (⟨0, 617350413329770⟩, ⟨0, 617349711107750⟩)
  | .score3 => (⟨298906750000000, 0⟩, ⟨298907090000000, 0⟩)
  | .score4 => (⟨1820791090054350, 0⟩, ⟨1820793161165058, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨617349711107750, 0⟩, ⟨617350413329770, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨35165500000000, 0⟩, ⟨35165540000000, 0⟩)

def priceD7Chunk095_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk105 compactSamplesD7Chunk105_checked ⟨0, by decide⟩]

theorem priceD7Chunk095_ledger : (compactLinkedCheck geometryD7Chunk095 priceD7Chunk095_scores priceD7Chunk095 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk095) 9330821018910720000000000000000 1968750000) = true := by decide +kernel

theorem priceD7Chunk095_checked : compactChargeCheck geometryD7Chunk095 priceD7Chunk095 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk095_ledger).1

theorem priceD7Chunk095_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk095) 9330821018910720000000000000000 1968750000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk095_ledger).2

end Goldbach.DS6.Finite
