import Goldbach.DoubleSieve6Data225GeometryD7Part16D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part45

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk079 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 153517644424040000000⟩, ⟨0, 153517476221470000000⟩)
  | .score2 => (⟨0, 4162032363262235268040⟩, ⟨0, 4162027803105371538470⟩)
  | .score3 => (⟨4298489334201160000000, 0⟩, ⟨4298494043873120000000, 0⟩)
  | .score4 => (⟨16034044408588625827574, 0⟩, ⟨16034061976409198437768, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4162027803105371538470, 0⟩, ⟨4162032363262235268040, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨307034952442940000000, 0⟩, ⟨307035288848080000000, 0⟩)

def priceD7Chunk079_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk089 compactSamplesD7Chunk089_checked ⟨0, by decide⟩]

theorem priceD7Chunk079_ledger : (compactLinkedCheck geometryD7Chunk079 priceD7Chunk079_scores priceD7Chunk079 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk079) 9330821018910720000000000000000 17143068661488000) = true := by decide +kernel

theorem priceD7Chunk079_checked : compactChargeCheck geometryD7Chunk079 priceD7Chunk079 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk079_ledger).1

theorem priceD7Chunk079_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk079) 9330821018910720000000000000000 17143068661488000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk079_ledger).2

end Goldbach.DS6.Finite
