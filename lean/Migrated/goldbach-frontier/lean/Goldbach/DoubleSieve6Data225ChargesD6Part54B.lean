import Goldbach.DoubleSieve6Data225GeometryD6Part54B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part113

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk267 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 4760804641291753400000000⟩, ⟨0, 4760800587992107800000000⟩)
  | .score2 => (⟨0, 1692729893772438722673428⟩, ⟨0, 1692728452599780845514276⟩)
  | .score3 => (⟨952160022382409800157844, 0⟩, ⟨952160833042257854164932, 0⟩)
  | .score4 => (⟨1904319901940801960552454, 0⟩, ⟨1904321523260376469577262, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1692728452599780845514276, 0⟩, ⟨1692729893772438722673428, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨476080058799210780000000, 0⟩, ⟨476080464129175340000000, 0⟩)

def priceD6Chunk267_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk225 compactSamplesD6Chunk225_checked ⟨1, by decide⟩]

theorem priceD6Chunk267_ledger : (compactLinkedCheck geometryD6Chunk267 priceD6Chunk267_scores priceD6Chunk267 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk267) 146932807680000000000000 7274702488500) = true := by decide +kernel

theorem priceD6Chunk267_checked : compactChargeCheck geometryD6Chunk267 priceD6Chunk267 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk267_ledger).1

theorem priceD6Chunk267_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk267) 146932807680000000000000 7274702488500 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk267_ledger).2

end Goldbach.DS6.Finite
