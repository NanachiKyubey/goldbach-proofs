import Goldbach.DoubleSieve6Data225GeometryD7Part32D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part89

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk159 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 328453278882390000000⟩, ⟨0, 328453185076020000000⟩)
  | .score2 => (⟨0, 989414475591585057478⟩, ⟨0, 989414193014468773204⟩)
  | .score3 => (⟨510927176784920000000, 0⟩, ⟨510927322705940000000, 0⟩)
  | .score4 => (⟨3198362967840029340516, 0⟩, ⟨3198363881293859560062, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨989414193014468773204, 0⟩, ⟨989414475591585057478, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨72989596683560000000, 0⟩, ⟨72989617529420000000, 0⟩)

def priceD7Chunk159_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk178 compactSamplesD7Chunk178_checked ⟨0, by decide⟩]

theorem priceD7Chunk159_ledger : (compactLinkedCheck geometryD7Chunk159 priceD7Chunk159_scores priceD7Chunk159 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk159) 9330821018910720000000000000000 4071659815465200) = true := by decide +kernel

theorem priceD7Chunk159_checked : compactChargeCheck geometryD7Chunk159 priceD7Chunk159 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk159_ledger).1

theorem priceD7Chunk159_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk159) 9330821018910720000000000000000 4071659815465200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk159_ledger).2

end Goldbach.DS6.Finite
