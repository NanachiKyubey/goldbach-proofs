import Goldbach.DoubleSieve6Data225GeometryD6Part16B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part34

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk080 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 301965616824640580000000⟩, ⟨0, 301965389239025960000000⟩)
  | .score2 => (⟨0, 249241393443961130954028⟩, ⟨0, 249241205595568614695736⟩)
  | .score3 => (⟨86275825496864560000000, 0⟩, ⟨86275890521325880000000, 0⟩)
  | .score4 => (⟨287585969955114537513920, 0⟩, ⟨287586186703232238232160, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨249241205595568614695736, 0⟩, ⟨249241393443961130954028, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨43137912748432280000000, 0⟩, ⟨43137945260662940000000, 0⟩)

def priceD6Chunk080_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk068 compactSamplesD6Chunk068_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk068 compactSamplesD6Chunk068_checked ⟨1, by decide⟩]

theorem priceD6Chunk080_ledger : (compactLinkedCheck geometryD6Chunk080 priceD6Chunk080_scores priceD6Chunk080 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk080) 146932807680000000000000 612915206400) = true := by decide +kernel

theorem priceD6Chunk080_checked : compactChargeCheck geometryD6Chunk080 priceD6Chunk080 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk080_ledger).1

theorem priceD6Chunk080_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk080) 146932807680000000000000 612915206400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk080_ledger).2

end Goldbach.DS6.Finite
