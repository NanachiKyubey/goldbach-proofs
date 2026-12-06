import Goldbach.DoubleSieve6Data225GeometryD6Part24D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part54

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk120 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 93569079639745470000000⟩, ⟨0, 93569039317154070000000⟩)
  | .score2 => (⟨0, 304965802558170754309750⟩, ⟨0, 304965671136428712264750⟩)
  | .score3 => (⟨280707117951462210000000, 0⟩, ⟨280707238919236410000000, 0⟩)
  | .score4 => (⟨466681578250758176462418, 0⟩, ⟨466681779362266117984778, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨304965671136428712264750, 0⟩, ⟨304965802558170754309750, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨62379359544769380000000, 0⟩, ⟨62379386426496980000000, 0⟩)

def priceD6Chunk120_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk107 compactSamplesD6Chunk107_checked ⟨0, by decide⟩]

theorem priceD6Chunk120_ledger : (compactLinkedCheck geometryD6Chunk120 priceD6Chunk120_scores priceD6Chunk120 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk120) 146932807680000000000000 816385578840) = true := by decide +kernel

theorem priceD6Chunk120_checked : compactChargeCheck geometryD6Chunk120 priceD6Chunk120 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk120_ledger).1

theorem priceD6Chunk120_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk120) 146932807680000000000000 816385578840 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk120_ledger).2

end Goldbach.DS6.Finite
