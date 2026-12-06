import Goldbach.DoubleSieve6Data225GeometryD7Part06D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part19

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk029 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 428193885817600000000⟩, ⟨0, 428193839549200000000⟩)
  | .score2 => (⟨0, 1094273047280291058880⟩, ⟨0, 1094272929038847783460⟩)
  | .score3 => (⟨321145379661900000000, 0⟩, ⟨321145414363200000000, 0⟩)
  | .score4 => (⟨2179030444654526939188, 0⟩, ⟨2179030680109227388864, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1094272929038847783460, 0⟩, ⟨1094273047280291058880, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨42819383954920000000, 0⟩, ⟨42819388581760000000, 0⟩)

def priceD7Chunk029_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk037 compactSamplesD7Chunk037_checked ⟨0, by decide⟩]

theorem priceD7Chunk029_ledger : (compactLinkedCheck geometryD7Chunk029 priceD7Chunk029_scores priceD7Chunk029 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk029) 9330821018910720000000000000000 2413712117202120) = true := by decide +kernel

theorem priceD7Chunk029_checked : compactChargeCheck geometryD7Chunk029 priceD7Chunk029 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk029_ledger).1

theorem priceD7Chunk029_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk029) 9330821018910720000000000000000 2413712117202120 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk029_ledger).2

end Goldbach.DS6.Finite
