import Goldbach.DoubleSieve6Data225GeometryD6Part35B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part76

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk172 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 164036209561683760000000⟩, ⟨0, 164036190213693420000000⟩)
  | .score2 => (⟨0, 109357438671630979456736⟩, ⟨0, 109357425772974806654712⟩)
  | .score3 => (⟨62489975662014729393396, 0⟩, ⟨62489983032677531793488, 0⟩)
  | .score4 => (⟨114564921010872863875938, 0⟩, ⟨114564934523750614411464, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨109357425772974806654712, 0⟩, ⟨109357438671630979456736, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨23433741459099060000000, 0⟩, ⟨23433744223097680000000, 0⟩)

def priceD6Chunk172_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk152 compactSamplesD6Chunk152_checked ⟨0, by decide⟩]

theorem priceD6Chunk172_ledger : (compactLinkedCheck geometryD6Chunk172 priceD6Chunk172_scores priceD6Chunk172 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk172) 146932807680000000000000 339796774980) = true := by decide +kernel

theorem priceD6Chunk172_checked : compactChargeCheck geometryD6Chunk172 priceD6Chunk172 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk172_ledger).1

theorem priceD6Chunk172_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk172) 146932807680000000000000 339796774980 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk172_ledger).2

end Goldbach.DS6.Finite
