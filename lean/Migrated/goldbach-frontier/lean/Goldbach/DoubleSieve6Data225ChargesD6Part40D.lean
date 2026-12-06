import Goldbach.DoubleSieve6Data225GeometryD6Part40D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part83

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk199 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 5352115664285782740000000⟩, ⟨0, 5352114804615102600000000⟩)
  | .score2 => (⟨0, 2907321203829932581858164⟩, ⟨0, 2907320736848470772316360⟩)
  | .score3 => (⟨1090245588524873475499620, 0⟩, ⟨1090245763642971801534138, 0⟩)
  | .score4 => (⟨3171622616610336999481380, 0⟩, ⟨3171623126044658105172762, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2907320736848470772316360, 0⟩, ⟨2907321203829932581858164, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨594679422735011400000000, 0⟩, ⟨594679518253975860000000, 0⟩)

def priceD6Chunk199_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk166 compactSamplesD6Chunk166_checked ⟨0, by decide⟩]

theorem priceD6Chunk199_ledger : (compactLinkedCheck geometryD6Chunk199 priceD6Chunk199_scores priceD6Chunk199 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk199) 146932807680000000000000 8901050450580) = true := by decide +kernel

theorem priceD6Chunk199_checked : compactChargeCheck geometryD6Chunk199 priceD6Chunk199 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk199_ledger).1

theorem priceD6Chunk199_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk199) 146932807680000000000000 8901050450580 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk199_ledger).2

end Goldbach.DS6.Finite
