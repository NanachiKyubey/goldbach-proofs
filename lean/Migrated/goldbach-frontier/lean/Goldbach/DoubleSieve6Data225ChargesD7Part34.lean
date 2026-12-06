import Goldbach.DoubleSieve6Data225GeometryD7Part34
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part93

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk166 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 239196232208090000000⟩, ⟨0, 239196128783060000000⟩)
  | .score2 => (⟨0, 4571303543905246773562⟩, ⟨0, 4571301567338969775508⟩)
  | .score3 => (⟨4305530318095080000000, 0⟩, ⟨4305532179745620000000, 0⟩)
  | .score4 => (⟨21200176638101471474324, 0⟩, ⟨21200185804758624147386, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4571301567338969775508, 0⟩, ⟨4571303543905246773562, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨478392257566120000000, 0⟩, ⟨478392464416180000000, 0⟩)

def priceD7Chunk166_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk185 compactSamplesD7Chunk185_checked ⟨0, by decide⟩]

theorem priceD7Chunk166_ledger : (compactLinkedCheck geometryD7Chunk166 priceD7Chunk166_scores priceD7Chunk166 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk166) 9330821018910720000000000000000 26661619110627900) = true := by decide +kernel

theorem priceD7Chunk166_checked : compactChargeCheck geometryD7Chunk166 priceD7Chunk166 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk166_ledger).1

theorem priceD7Chunk166_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk166) 9330821018910720000000000000000 26661619110627900 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk166_ledger).2

end Goldbach.DS6.Finite
