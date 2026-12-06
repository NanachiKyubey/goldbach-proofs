import Goldbach.DoubleSieve6Data225GeometryD7Part37B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part102

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk184 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 578110735242600000000⟩, ⟨0, 578110035980540000000⟩)
  | .score2 => (⟨0, 1082810202651290276700⟩, ⟨0, 1082808892922813123930⟩)
  | .score3 => (⟨330348591988880000000, 0⟩, ⟨330348991567200000000, 0⟩)
  | .score4 => (⟨3621052474206005861434, 0⟩, ⟨3621056854106811746460, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1082808892922813123930, 0⟩, ⟨1082810202651290276700, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨82587147997220000000, 0⟩, ⟨82587247891800000000, 0⟩)

def priceD7Chunk184_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk203 compactSamplesD7Chunk203_checked ⟨0, by decide⟩]

theorem priceD7Chunk184_ledger : (compactLinkedCheck geometryD7Chunk184 priceD7Chunk184_scores priceD7Chunk184 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk184) 9330821018910720000000000000000 4587449167559160) = true := by decide +kernel

theorem priceD7Chunk184_checked : compactChargeCheck geometryD7Chunk184 priceD7Chunk184 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk184_ledger).1

theorem priceD7Chunk184_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk184) 9330821018910720000000000000000 4587449167559160 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk184_ledger).2

end Goldbach.DS6.Finite
