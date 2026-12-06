import Goldbach.DoubleSieve6Data225GeometryD7Part26
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part72

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk126 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 126672554466563402⟩, ⟨0, 126672552786564060⟩)
  | .score3 => (⟨116116552200000000, 0⟩, ⟨116116553740000000, 0⟩)
  | .score4 => (⟨464905955906046660, 0⟩, ⟨464905962071878822, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨126672552786564060, 0⟩, ⟨126672554466563402, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨10556050200000000, 0⟩, ⟨10556050340000000, 0⟩)

def priceD7Chunk126_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk144 compactSamplesD7Chunk144_checked ⟨0, by decide⟩]

theorem priceD7Chunk126_ledger : (compactLinkedCheck geometryD7Chunk126 priceD7Chunk126_scores priceD7Chunk126 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk126) 9330821018910720000000000000000 590601012120) = true := by decide +kernel

theorem priceD7Chunk126_checked : compactChargeCheck geometryD7Chunk126 priceD7Chunk126 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk126_ledger).1

theorem priceD7Chunk126_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk126) 9330821018910720000000000000000 590601012120 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk126_ledger).2

end Goldbach.DS6.Finite
