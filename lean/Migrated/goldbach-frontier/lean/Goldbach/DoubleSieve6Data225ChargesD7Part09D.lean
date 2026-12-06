import Goldbach.DoubleSieve6Data225GeometryD7Part09D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part26

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk044 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨169029461903640000000, 0⟩, ⟨169029554302600000000, 0⟩)
  | .score2 => (⟨0, 1145644329670693290650⟩, ⟨0, 1145643703411309076910⟩)
  | .score3 => (⟨1394493060705030000000, 0⟩, ⟨1394493822996450000000, 0⟩)
  | .score4 => (⟨4413546205340378921022, 0⟩, ⟨4413548617979422390730, 0⟩)
  | .residual1 => (⟨169029461903640000000, 0⟩, ⟨169029554302600000000, 0⟩)
  | .residual2 => (⟨1145643703411309076910, 0⟩, ⟨1145644329670693290650, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨84514730951820000000, 0⟩, ⟨84514777151300000000, 0⟩)

def priceD7Chunk044_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk052 compactSamplesD7Chunk052_checked ⟨0, by decide⟩]

theorem priceD7Chunk044_ledger : (compactLinkedCheck geometryD7Chunk044 priceD7Chunk044_scores priceD7Chunk044 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk044) 9330821018910720000000000000000 4729617668097000) = true := by decide +kernel

theorem priceD7Chunk044_checked : compactChargeCheck geometryD7Chunk044 priceD7Chunk044 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk044_ledger).1

theorem priceD7Chunk044_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk044) 9330821018910720000000000000000 4729617668097000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk044_ledger).2

end Goldbach.DS6.Finite
