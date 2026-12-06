import Goldbach.DoubleSieve6Data225GeometryD7Part18B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part49

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk087 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 9452265722500000000⟩, ⟨0, 9452264219250000000⟩)
  | .score2 => (⟨0, 256261330681535472500⟩, ⟨0, 256261289926772894250⟩)
  | .score3 => (⟨264663398139000000000, 0⟩, ⟨264663440230000000000, 0⟩)
  | .score4 => (⟨987236293765828805850, 0⟩, ⟨987236450771909484500, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨256261289926772894250, 0⟩, ⟨256261330681535472500, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨18904528438500000000, 0⟩, ⟨18904531445000000000, 0⟩)

def priceD7Chunk087_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk097 compactSamplesD7Chunk097_checked ⟨0, by decide⟩]

theorem priceD7Chunk087_ledger : (compactLinkedCheck geometryD7Chunk087 priceD7Chunk087_scores priceD7Chunk087 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk087) 9330821018910720000000000000000 1055150238303000) = true := by decide +kernel

theorem priceD7Chunk087_checked : compactChargeCheck geometryD7Chunk087 priceD7Chunk087 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk087_ledger).1

theorem priceD7Chunk087_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk087) 9330821018910720000000000000000 1055150238303000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk087_ledger).2

end Goldbach.DS6.Finite
