import Goldbach.DoubleSieve6Data225GeometryD7Part11D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part31

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk054 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨119381479358880000000, 0⟩, ⟨119381509374320000000, 0⟩)
  | .score2 => (⟨0, 344879765085294540790⟩, ⟨0, 344879678374061365860⟩)
  | .score3 => (⟨537216657114960000000, 0⟩, ⟨537216792184440000000, 0⟩)
  | .score4 => (⟨1565223537718397070396, 0⟩, ⟨1565223931254089836794, 0⟩)
  | .residual1 => (⟨119381479358880000000, 0⟩, ⟨119381509374320000000, 0⟩)
  | .residual2 => (⟨344879678374061365860, 0⟩, ⟨344879765085294540790, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨29845369839720000000, 0⟩, ⟨29845377343580000000, 0⟩)

def priceD7Chunk054_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk062 compactSamplesD7Chunk062_checked ⟨0, by decide⟩]

theorem priceD7Chunk054_ledger : (compactLinkedCheck geometryD7Chunk054 priceD7Chunk054_scores priceD7Chunk054 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk054) 9330821018910720000000000000000 1669270096903500) = true := by decide +kernel

theorem priceD7Chunk054_checked : compactChargeCheck geometryD7Chunk054 priceD7Chunk054 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk054_ledger).1

theorem priceD7Chunk054_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk054) 9330821018910720000000000000000 1669270096903500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk054_ledger).2

end Goldbach.DS6.Finite
