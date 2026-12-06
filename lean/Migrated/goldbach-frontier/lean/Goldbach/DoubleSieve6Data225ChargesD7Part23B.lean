import Goldbach.DoubleSieve6Data225GeometryD7Part23B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part66

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk115 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 37548115106997880⟩, ⟨0, 37548114609220292⟩)
  | .score3 => (⟨34698494140000000, 0⟩, ⟨34698494600000000, 0⟩)
  | .score4 => (⟨132807323770433292, 0⟩, ⟨132807325531067880, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨37548114609220292, 0⟩, ⟨37548115106997880, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3017260360000000, 0⟩, ⟨3017260400000000, 0⟩)

def priceD7Chunk115_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk131 compactSamplesD7Chunk131_checked ⟨0, by decide⟩]

theorem priceD7Chunk115_ledger : (compactLinkedCheck geometryD7Chunk115 priceD7Chunk115_scores priceD7Chunk115 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk115) 9330821018910720000000000000000 168743146320) = true := by decide +kernel

theorem priceD7Chunk115_checked : compactChargeCheck geometryD7Chunk115 priceD7Chunk115 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk115_ledger).1

theorem priceD7Chunk115_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk115) 9330821018910720000000000000000 168743146320 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk115_ledger).2

end Goldbach.DS6.Finite
