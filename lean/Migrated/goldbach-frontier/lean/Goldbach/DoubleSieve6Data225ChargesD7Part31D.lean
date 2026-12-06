import Goldbach.DoubleSieve6Data225GeometryD7Part31D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part87

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk154 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 428484850185990000000⟩, ⟨0, 428484805704800000000⟩)
  | .score2 => (⟨0, 996135416122621491990⟩, ⟨0, 996135312713390824800⟩)
  | .score3 => (⟨362564066365600000000, 0⟩, ⟨362564104003530000000, 0⟩)
  | .score4 => (⟨2873960573417247054880, 0⟩, ⟨2873960871764317048194, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨996135312713390824800, 0⟩, ⟨996135416122621491990, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨65920739339200000000, 0⟩, ⟨65920746182460000000, 0⟩)

def priceD7Chunk154_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk173 compactSamplesD7Chunk173_checked ⟨0, by decide⟩]

theorem priceD7Chunk154_ledger : (compactLinkedCheck geometryD7Chunk154 priceD7Chunk154_scores priceD7Chunk154 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk154) 9330821018910720000000000000000 3682909858231800) = true := by decide +kernel

theorem priceD7Chunk154_checked : compactChargeCheck geometryD7Chunk154 priceD7Chunk154 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk154_ledger).1

theorem priceD7Chunk154_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk154) 9330821018910720000000000000000 3682909858231800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk154_ledger).2

end Goldbach.DS6.Finite
