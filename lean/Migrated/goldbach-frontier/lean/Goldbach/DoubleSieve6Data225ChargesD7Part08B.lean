import Goldbach.DoubleSieve6Data225GeometryD7Part08B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part23

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk037 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 1987335364777040979540⟩, ⟨0, 1987334253684202084830⟩)
  | .score3 => (⟨1916358653154900000000, 0⟩, ⟨1916359724566200000000, 0⟩)
  | .score4 => (⟨6643375373922160209034, 0⟩, ⟨6643379088147278792092, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1987334253684202084830, 0⟩, ⟨1987335364777040979540, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨127757243543660000000, 0⟩, ⟨127757314971080000000, 0⟩)

def priceD7Chunk037_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk045 compactSamplesD7Chunk045_checked ⟨0, by decide⟩]

theorem priceD7Chunk037_ledger : (compactLinkedCheck geometryD7Chunk037 priceD7Chunk037_scores priceD7Chunk037 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk037) 9330821018910720000000000000000 7157683181930400) = true := by decide +kernel

theorem priceD7Chunk037_checked : compactChargeCheck geometryD7Chunk037 priceD7Chunk037 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk037_ledger).1

theorem priceD7Chunk037_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk037) 9330821018910720000000000000000 7157683181930400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk037_ledger).2

end Goldbach.DS6.Finite
