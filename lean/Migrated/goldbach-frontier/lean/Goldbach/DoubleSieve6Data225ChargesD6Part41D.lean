import Goldbach.DoubleSieve6Data225GeometryD6Part41D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part84

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk204 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3021081298612725810000000⟩, ⟨0, 3021080709221210670000000⟩)
  | .score2 => (⟨0, 1554708031069830809701452⟩, ⟨0, 1554707727757330595506164⟩)
  | .score3 => (⟨424011317009711289750138, 0⟩, ⟨424011399731325381709734, 0⟩)
  | .score4 => (⟨1696044791026101597756762, 0⟩, ⟨1696045121912464903776966, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1554707727757330595506164, 0⟩, ⟨1554708031069830809701452, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨318008495707495860000000, 0⟩, ⟨318008557748707980000000, 0⟩)

def priceD6Chunk204_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk168 compactSamplesD6Chunk168_checked ⟨1, by decide⟩]

theorem priceD6Chunk204_ledger : (compactLinkedCheck geometryD6Chunk204 priceD6Chunk204_scores priceD6Chunk204 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk204) 146932807680000000000000 4807445428800) = true := by decide +kernel

theorem priceD6Chunk204_checked : compactChargeCheck geometryD6Chunk204 priceD6Chunk204 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk204_ledger).1

theorem priceD6Chunk204_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk204) 146932807680000000000000 4807445428800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk204_ledger).2

end Goldbach.DS6.Finite
