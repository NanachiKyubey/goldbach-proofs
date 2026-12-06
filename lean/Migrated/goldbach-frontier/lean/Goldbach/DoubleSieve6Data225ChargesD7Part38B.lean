import Goldbach.DoubleSieve6Data225GeometryD7Part38B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part103

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk187 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 984472871067600000000⟩, ⟨0, 984472748013200000000⟩)
  | .score2 => (⟨0, 2187716583358574459880⟩, ⟨0, 2187716309904465721160⟩)
  | .score3 => (⟨984472748013200000000, 0⟩, ⟨984472871067600000000, 0⟩)
  | .score4 => (⟨8681719713241132968120, 0⟩, ⟨8681720798414706779160, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2187716309904465721160, 0⟩, ⟨2187716583358574459880, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨196894549602640000000, 0⟩, ⟨196894574213520000000, 0⟩)

def priceD7Chunk187_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk206 compactSamplesD7Chunk206_checked ⟨0, by decide⟩]

theorem priceD7Chunk187_ledger : (compactLinkedCheck geometryD7Chunk187 priceD7Chunk187_scores priceD7Chunk187 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk187) 9330821018910720000000000000000 10930349720661840) = true := by decide +kernel

theorem priceD7Chunk187_checked : compactChargeCheck geometryD7Chunk187 priceD7Chunk187 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk187_ledger).1

theorem priceD7Chunk187_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk187) 9330821018910720000000000000000 10930349720661840 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk187_ledger).2

end Goldbach.DS6.Finite
