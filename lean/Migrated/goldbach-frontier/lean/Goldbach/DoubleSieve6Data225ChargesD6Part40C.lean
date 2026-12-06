import Goldbach.DoubleSieve6Data225GeometryD6Part40C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part83

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk198 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 5359527649911247020000000⟩, ⟨0, 5359526144026387560000000⟩)
  | .score2 => (⟨0, 2779013463586511061870856⟩, ⟨0, 2779012682757570078662768⟩)
  | .score3 => (⟨595502845341530350817916, 0⟩, ⟨595503012662053558763922, 0⟩)
  | .score4 => (⟨2779012623207279589480684, 0⟩, ⟨2779013404036203840634778, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2779012682757570078662768, 0⟩, ⟨2779013463586511061870856, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨59550290489182084, 0⟩, ⟨59550307221236078, 0⟩)
  | .rough => (⟨595502904891820840000000, 0⟩, ⟨595503072212360780000000, 0⟩)

def priceD6Chunk198_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk165 compactSamplesD6Chunk165_checked ⟨1, by decide⟩]

theorem priceD6Chunk198_ledger : (compactLinkedCheck geometryD6Chunk198 priceD6Chunk198_scores priceD6Chunk198 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk198) 146932807680000000000000 8470226440320) = true := by decide +kernel

theorem priceD6Chunk198_checked : compactChargeCheck geometryD6Chunk198 priceD6Chunk198 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk198_ledger).1

theorem priceD6Chunk198_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk198) 146932807680000000000000 8470226440320 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk198_ledger).2

end Goldbach.DS6.Finite
