import Goldbach.DoubleSieve6Data225GeometryD7Part31E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part87

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk155 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 543571992958590000000⟩, ⟨0, 543571866347940000000⟩)
  | .score2 => (⟨0, 1637426181858801852718⟩, ⟨0, 1637425800463888395588⟩)
  | .score3 => (⟨845556236541240000000, 0⟩, ⟨845556433491140000000, 0⟩)
  | .score4 => (⟨5293113925153621599252, 0⟩, ⟨5293115158044129878022, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1637425800463888395588, 0⟩, ⟨1637426181858801852718, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨120793748077320000000, 0⟩, ⟨120793776213020000000, 0⟩)

def priceD7Chunk155_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk174 compactSamplesD7Chunk174_checked ⟨0, by decide⟩]

theorem priceD7Chunk155_ledger : (compactLinkedCheck geometryD7Chunk155 priceD7Chunk155_scores priceD7Chunk155 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk155) 9330821018910720000000000000000 6736654719830700) = true := by decide +kernel

theorem priceD7Chunk155_checked : compactChargeCheck geometryD7Chunk155 priceD7Chunk155 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk155_ledger).1

theorem priceD7Chunk155_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk155) 9330821018910720000000000000000 6736654719830700 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk155_ledger).2

end Goldbach.DS6.Finite
