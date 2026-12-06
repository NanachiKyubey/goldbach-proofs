import Goldbach.DoubleSieve6Data225GeometryD7Part31C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part86

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk153 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 240388085081860000000⟩, ⟨0, 240388011539600000000⟩)
  | .score2 => (⟨0, 634308330735747365972⟩, ⟨0, 634308138425211941200⟩)
  | .score3 => (⟨283025299941450000000, 0⟩, ⟨283025384721210000000, 0⟩)
  | .score4 => (⟨1860367641009802078860, 0⟩, ⟨1860368202796629500488, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨634308138425211941200, 0⟩, ⟨634308330735747365972, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨42603798491600000000, 0⟩, ⟨42603811359320000000, 0⟩)

def priceD7Chunk153_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk171 compactSamplesD7Chunk171_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk172 compactSamplesD7Chunk172_checked ⟨0, by decide⟩]

theorem priceD7Chunk153_ledger : (compactLinkedCheck geometryD7Chunk153 priceD7Chunk153_scores priceD7Chunk153 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk153) 9330821018910720000000000000000 2376119227374900) = true := by decide +kernel

theorem priceD7Chunk153_checked : compactChargeCheck geometryD7Chunk153 priceD7Chunk153 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk153_ledger).1

theorem priceD7Chunk153_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk153) 9330821018910720000000000000000 2376119227374900 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk153_ledger).2

end Goldbach.DS6.Finite
