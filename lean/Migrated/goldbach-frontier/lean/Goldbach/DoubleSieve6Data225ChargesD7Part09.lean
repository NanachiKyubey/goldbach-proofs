import Goldbach.DoubleSieve6Data225GeometryD7Part09
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part25

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk041 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 1988707280298501623490⟩, ⟨0, 1988704765061185742550⟩)
  | .score3 => (⟨1917680218126500000000, 0⟩, ⟨1917682643534700000000, 0⟩)
  | .score4 => (⟨6647956798267186461490, 0⟩, ⟨6647965206347313353302, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1988704765061185742550, 0⟩, ⟨1988707280298501623490, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨127845347875100000000, 0⟩, ⟨127845509568980000000, 0⟩)

def priceD7Chunk041_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk049 compactSamplesD7Chunk049_checked ⟨0, by decide⟩]

theorem priceD7Chunk041_ledger : (compactLinkedCheck geometryD7Chunk041 priceD7Chunk041_scores priceD7Chunk041 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk041) 9330821018910720000000000000000 7167486478498920) = true := by decide +kernel

theorem priceD7Chunk041_checked : compactChargeCheck geometryD7Chunk041 priceD7Chunk041 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk041_ledger).1

theorem priceD7Chunk041_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk041) 9330821018910720000000000000000 7167486478498920 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk041_ledger).2

end Goldbach.DS6.Finite
