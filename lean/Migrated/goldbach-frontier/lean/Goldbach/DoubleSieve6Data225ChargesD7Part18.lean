import Goldbach.DoubleSieve6Data225GeometryD7Part18
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part48

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk086 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 460266181900000000⟩, ⟨0, 460266099400000000⟩)
  | .score2 => (⟨0, 2863877534395054380⟩, ⟨0, 2863877021061887880⟩)
  | .score3 => (⟨2301330497000000000, 0⟩, ⟨2301330909500000000, 0⟩)
  | .score4 => (⟨9573533008044958424, 0⟩, ⟨9573534724044625124, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2863877021061887880, 0⟩, ⟨2863877534395054380, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨184106439760000000, 0⟩, ⟨184106472760000000, 0⟩)

def priceD7Chunk086_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk096 compactSamplesD7Chunk096_checked ⟨0, by decide⟩]

theorem priceD7Chunk086_ledger : (compactLinkedCheck geometryD7Chunk086 priceD7Chunk086_scores priceD7Chunk086 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk086) 9330821018910720000000000000000 10326366760500) = true := by decide +kernel

theorem priceD7Chunk086_checked : compactChargeCheck geometryD7Chunk086 priceD7Chunk086 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk086_ledger).1

theorem priceD7Chunk086_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk086) 9330821018910720000000000000000 10326366760500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk086_ledger).2

end Goldbach.DS6.Finite
