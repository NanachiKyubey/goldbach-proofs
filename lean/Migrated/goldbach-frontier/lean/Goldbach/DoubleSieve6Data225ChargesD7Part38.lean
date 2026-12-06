import Goldbach.DoubleSieve6Data225GeometryD7Part38
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part103

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk186 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1250965020265980000000⟩, ⟨0, 1250964867504420000000⟩)
  | .score2 => (⟨0, 4169881441041401583298⟩, ⟨0, 4169880931836440909742⟩)
  | .score3 => (⟨2918918024176980000000, 0⟩, ⟨2918918380620620000000, 0⟩)
  | .score4 => (⟨18468275430773480703174, 0⟩, ⟨18468277686026716505706, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4169880931836440909742, 0⟩, ⟨4169881441041401583298, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨416988289168140000000, 0⟩, ⟨416988340088660000000, 0⟩)

def priceD7Chunk186_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk205 compactSamplesD7Chunk205_checked ⟨0, by decide⟩]

theorem priceD7Chunk186_ledger : (compactLinkedCheck geometryD7Chunk186 priceD7Chunk186_scores priceD7Chunk186 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk186) 9330821018910720000000000000000 23131316137653360) = true := by decide +kernel

theorem priceD7Chunk186_checked : compactChargeCheck geometryD7Chunk186 priceD7Chunk186 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk186_ledger).1

theorem priceD7Chunk186_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk186) 9330821018910720000000000000000 23131316137653360 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk186_ledger).2

end Goldbach.DS6.Finite
