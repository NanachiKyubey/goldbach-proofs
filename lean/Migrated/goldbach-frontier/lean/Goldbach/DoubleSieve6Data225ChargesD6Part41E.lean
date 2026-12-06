import Goldbach.DoubleSieve6Data225GeometryD6Part41E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part85

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk205 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1293323490890264900000000⟩, ⟨0, 1293323099264945610000000⟩)
  | .score2 => (⟨0, 665569780919729563397080⟩, ⟨0, 665569579381614932043612⟩)
  | .score3 => (⟨136139273606836380000000, 0⟩, ⟨136139314830554200000000, 0⟩)
  | .score4 => (⟨756329072429626917570882, 0⟩, ⟨756329301450213224971380, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨665569579381614932043612, 0⟩, ⟨665569780919729563397080, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨136139273606836380000000, 0⟩, ⟨136139314830554200000000, 0⟩)

def priceD6Chunk205_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk169 compactSamplesD6Chunk169_checked ⟨0, by decide⟩]

theorem priceD6Chunk205_ledger : (compactLinkedCheck geometryD6Chunk205 priceD6Chunk205_scores priceD6Chunk205 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk205) 146932807680000000000000 2074867250400) = true := by decide +kernel

theorem priceD6Chunk205_checked : compactChargeCheck geometryD6Chunk205 priceD6Chunk205 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk205_ledger).1

theorem priceD6Chunk205_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk205) 146932807680000000000000 2074867250400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk205_ledger).2

end Goldbach.DS6.Finite
