import Goldbach.DoubleSieve6Data225GeometryD7Part16E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part45

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk080 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 15993616787200000000⟩, ⟨0, 15993615947350000000⟩)
  | .score2 => (⟨0, 99515805444374941440⟩, ⟨0, 99515800218643306470⟩)
  | .score3 => (⟨79968079736750000000, 0⟩, ⟨79968083936000000000, 0⟩)
  | .score4 => (⟨332667147090671572706, 0⟩, ⟨332667164559548179712, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨99515800218643306470, 0⟩, ⟨99515805444374941440, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨6397446378940000000, 0⟩, ⟨6397446714880000000, 0⟩)

def priceD7Chunk080_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk090 compactSamplesD7Chunk090_checked ⟨0, by decide⟩]

theorem priceD7Chunk080_ledger : (compactLinkedCheck geometryD7Chunk080 priceD7Chunk080_scores priceD7Chunk080 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk080) 9330821018910720000000000000000 358599021858000) = true := by decide +kernel

theorem priceD7Chunk080_checked : compactChargeCheck geometryD7Chunk080 priceD7Chunk080 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk080_ledger).1

theorem priceD7Chunk080_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk080) 9330821018910720000000000000000 358599021858000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk080_ledger).2

end Goldbach.DS6.Finite
