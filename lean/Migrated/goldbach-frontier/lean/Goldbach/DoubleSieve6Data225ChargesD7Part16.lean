import Goldbach.DoubleSieve6Data225GeometryD7Part16
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part43

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk076 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 55904093884710000000⟩, ⟨0, 55904088001680000000⟩)
  | .score2 => (⟨0, 218094920744392796190⟩, ⟨0, 218094897793319405520⟩)
  | .score3 => (⟨136654437337440000000, 0⟩, ⟨136654451718180000000, 0⟩)
  | .score4 => (⟨643241973784743166608, 0⟩, ⟨643242041475889991526, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨218094897793319405520, 0⟩, ⟨218094920744392796190, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨12423130667040000000, 0⟩, ⟨12423131974380000000, 0⟩)

def priceD7Chunk076_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk086 compactSamplesD7Chunk086_checked ⟨0, by decide⟩]

theorem priceD7Chunk076_ledger : (compactLinkedCheck geometryD7Chunk076 priceD7Chunk076_scores priceD7Chunk076 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk076) 9330821018910720000000000000000 696557122695000) = true := by decide +kernel

theorem priceD7Chunk076_checked : compactChargeCheck geometryD7Chunk076 priceD7Chunk076 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk076_ledger).1

theorem priceD7Chunk076_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk076) 9330821018910720000000000000000 696557122695000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk076_ledger).2

end Goldbach.DS6.Finite
