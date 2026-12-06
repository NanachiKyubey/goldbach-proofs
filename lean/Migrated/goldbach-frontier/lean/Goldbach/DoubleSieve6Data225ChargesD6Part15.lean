import Goldbach.DoubleSieve6Data225GeometryD6Part15
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part31

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk071 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 264800012901931800000000⟩, ⟨0, 264799810009566000000000⟩)
  | .score2 => (⟨0, 264799942288595026151520⟩, ⟨0, 264799739396283330782400⟩)
  | .score3 => (⟨198599857507174500000000, 0⟩, ⟨198600009676448850000000, 0⟩)
  | .score4 => (⟨284414494042950921709800, 0⟩, ⟨284414711964291432111540, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨264799739396283330782400, 0⟩, ⟨264799942288595026151520, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨44133301668261000000000, 0⟩, ⟨44133335483655300000000, 0⟩)

def priceD6Chunk071_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk061 compactSamplesD6Chunk061_checked ⟨1, by decide⟩]

theorem priceD6Chunk071_ledger : (compactLinkedCheck geometryD6Chunk071 priceD6Chunk071_scores priceD6Chunk071 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk071) 146932807680000000000000 637296178500) = true := by decide +kernel

theorem priceD6Chunk071_checked : compactChargeCheck geometryD6Chunk071 priceD6Chunk071 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk071_ledger).1

theorem priceD6Chunk071_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk071) 146932807680000000000000 637296178500 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk071_ledger).2

end Goldbach.DS6.Finite
