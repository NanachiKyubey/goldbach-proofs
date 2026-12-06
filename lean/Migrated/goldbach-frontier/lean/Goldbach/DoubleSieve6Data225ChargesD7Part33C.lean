import Goldbach.DoubleSieve6Data225GeometryD7Part33C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part91

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk163 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 187088125212080000000⟩, ⟨0, 187088042622480000000⟩)
  | .score2 => (⟨0, 3741760745613223006448⟩, ⟨0, 3741759093821999348688⟩)
  | .score3 => (⟨3554672809827120000000, 0⟩, ⟨3554674379029520000000, 0⟩)
  | .score4 => (⟨16572136871513097067536, 0⟩, ⟨16572144187246033166256, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3741759093821999348688, 0⟩, ⟨3741760745613223006448, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨374176085244960000000, 0⟩, ⟨374176250424160000000, 0⟩)

def priceD7Chunk163_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk182 compactSamplesD7Chunk182_checked ⟨0, by decide⟩]

theorem priceD7Chunk163_ledger : (compactLinkedCheck geometryD7Chunk163 priceD7Chunk163_scores priceD7Chunk163 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk163) 9330821018910720000000000000000 20839129156125000) = true := by decide +kernel

theorem priceD7Chunk163_checked : compactChargeCheck geometryD7Chunk163 priceD7Chunk163 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk163_ledger).1

theorem priceD7Chunk163_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk163) 9330821018910720000000000000000 20839129156125000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk163_ledger).2

end Goldbach.DS6.Finite
