import Goldbach.DoubleSieve6Data225GeometryD7Part32
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part88

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk156 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 393752086221850000000⟩, ⟨0, 393751924533600000000⟩)
  | .score2 => (⟨0, 1890009273610957902922⟩, ⟨0, 1890008497507661876832⟩)
  | .score3 => (⟨1338756543414240000000, 0⟩, ⟨1338757093154290000000, 0⟩)
  | .score4 => (⟨6936595086110479227552, 0⟩, ⟨6936597934517942277542, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1890008497507661876832, 0⟩, ⟨1890009273610957902922, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨157500769813440000000, 0⟩, ⟨157500834488740000000, 0⟩)

def priceD7Chunk156_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk175 compactSamplesD7Chunk175_checked ⟨0, by decide⟩]

theorem priceD7Chunk156_ledger : (compactLinkedCheck geometryD7Chunk156 priceD7Chunk156_scores priceD7Chunk156 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk156) 9330821018910720000000000000000 8773328343294900) = true := by decide +kernel

theorem priceD7Chunk156_checked : compactChargeCheck geometryD7Chunk156 priceD7Chunk156 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk156_ledger).1

theorem priceD7Chunk156_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk156) 9330821018910720000000000000000 8773328343294900 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk156_ledger).2

end Goldbach.DS6.Finite
