import Goldbach.DoubleSieve6Data225GeometryD7Part16C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part44

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk078 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 107231935613050000000⟩, ⟨0, 107231876064840000000⟩)
  | .score2 => (⟨0, 2907175836830895468050⟩, ⟨0, 2907174222413359788840⟩)
  | .score3 => (⟨3002492529815520000000, 0⟩, ⟨3002494197165400000000, 0⟩)
  | .score4 => (⟨11199771551477975665128, 0⟩, ⟨11199777770956481255810, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2907174222413359788840, 0⟩, ⟨2907175836830895468050, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨214463752129680000000, 0⟩, ⟨214463871226100000000, 0⟩)

def priceD7Chunk078_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk088 compactSamplesD7Chunk088_checked ⟨0, by decide⟩]

theorem priceD7Chunk078_ledger : (compactLinkedCheck geometryD7Chunk078 priceD7Chunk078_scores priceD7Chunk078 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk078) 9330821018910720000000000000000 11974616804367000) = true := by decide +kernel

theorem priceD7Chunk078_checked : compactChargeCheck geometryD7Chunk078 priceD7Chunk078 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk078_ledger).1

theorem priceD7Chunk078_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk078) 9330821018910720000000000000000 11974616804367000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk078_ledger).2

end Goldbach.DS6.Finite
