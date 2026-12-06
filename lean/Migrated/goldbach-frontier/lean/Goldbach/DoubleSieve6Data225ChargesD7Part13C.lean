import Goldbach.DoubleSieve6Data225GeometryD7Part13C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part37

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk064 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 198985652364660000000⟩, ⟨0, 198985591654080000000⟩)
  | .score2 => (⟨0, 446401579338208861460⟩, ⟨0, 446401443140958092480⟩)
  | .score3 => (⟨123181556738240000000, 0⟩, ⟨123181594320980000000, 0⟩)
  | .score4 => (⟨968606923092857057856, 0⟩, ⟨968607218615199174012, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨446401443140958092480, 0⟩, ⟨446401579338208861460, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨18951008728960000000, 0⟩, ⟨18951014510920000000, 0⟩)

def priceD7Chunk064_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk074 compactSamplesD7Chunk074_checked ⟨0, by decide⟩]

theorem priceD7Chunk064_ledger : (compactLinkedCheck geometryD7Chunk064 priceD7Chunk064_scores priceD7Chunk064 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk064) 9330821018910720000000000000000 1062964582974000) = true := by decide +kernel

theorem priceD7Chunk064_checked : compactChargeCheck geometryD7Chunk064 priceD7Chunk064 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk064_ledger).1

theorem priceD7Chunk064_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk064) 9330821018910720000000000000000 1062964582974000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk064_ledger).2

end Goldbach.DS6.Finite
