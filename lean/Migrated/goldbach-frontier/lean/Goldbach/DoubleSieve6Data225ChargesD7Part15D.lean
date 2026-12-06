import Goldbach.DoubleSieve6Data225GeometryD7Part15D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part42

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk074 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 395273423999880000000⟩, ⟨0, 395273194166790000000⟩)
  | .score2 => (⟨0, 1542053901408401185320⟩, ⟨0, 1542053004775863837310⟩)
  | .score3 => (⟨966223363518820000000, 0⟩, ⟨966223925333040000000, 0⟩)
  | .score4 => (⟨4548080805690010594374, 0⟩, ⟨4548083450188753659528, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1542053004775863837310, 0⟩, ⟨1542053901408401185320, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨87838487592620000000, 0⟩, ⟨87838538666640000000, 0⟩)

def priceD7Chunk074_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk084 compactSamplesD7Chunk084_checked ⟨0, by decide⟩]

theorem priceD7Chunk074_ledger : (compactLinkedCheck geometryD7Chunk074 priceD7Chunk074_scores priceD7Chunk074 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk074) 9330821018910720000000000000000 4915758340206000) = true := by decide +kernel

theorem priceD7Chunk074_checked : compactChargeCheck geometryD7Chunk074 priceD7Chunk074 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk074_ledger).1

theorem priceD7Chunk074_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk074) 9330821018910720000000000000000 4915758340206000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk074_ledger).2

end Goldbach.DS6.Finite
