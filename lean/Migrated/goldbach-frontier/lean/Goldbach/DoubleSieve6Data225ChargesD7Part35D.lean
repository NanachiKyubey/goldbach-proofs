import Goldbach.DoubleSieve6Data225GeometryD7Part35D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part97

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk174 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨121901515179870000000, 0⟩, ⟨121901554486470000000, 0⟩)
  | .score2 => (⟨0, 686260217464840253906⟩, ⟨0, 686259996183364579226⟩)
  | .score3 => (⟨893944444652380000000, 0⟩, ⟨893944732900780000000, 0⟩)
  | .score4 => (⟨3617378401666166191654, 0⟩, ⟨3617379568073701595374, 0⟩)
  | .residual1 => (⟨121901515179870000000, 0⟩, ⟨121901554486470000000, 0⟩)
  | .residual2 => (⟨686259996183364579226, 0⟩, ⟨686260217464840253906, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨81267676786580000000, 0⟩, ⟨81267702990980000000, 0⟩)

def priceD7Chunk174_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk193 compactSamplesD7Chunk193_checked ⟨0, by decide⟩]

theorem priceD7Chunk174_ledger : (compactLinkedCheck geometryD7Chunk174 priceD7Chunk174_scores priceD7Chunk174 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk174) 9330821018910720000000000000000 4524816431167200) = true := by decide +kernel

theorem priceD7Chunk174_checked : compactChargeCheck geometryD7Chunk174 priceD7Chunk174 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk174_ledger).1

theorem priceD7Chunk174_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk174) 9330821018910720000000000000000 4524816431167200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk174_ledger).2

end Goldbach.DS6.Finite
