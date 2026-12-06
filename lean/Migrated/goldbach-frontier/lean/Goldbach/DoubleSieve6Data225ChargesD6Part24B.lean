import Goldbach.DoubleSieve6Data225GeometryD6Part24B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part53

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk117 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 78788722989295140000000⟩, ⟨0, 78788713182168930000000⟩)
  | .score2 => (⟨0, 256792801975551762504500⟩, ⟨0, 256792770011593936510250⟩)
  | .score3 => (⟨183840330758394170000000, 0⟩, ⟨183840353641688660000000, 0⟩)
  | .score4 => (⟨420789932241500193794222, 0⟩, ⟨420789984618799006229756, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨256792770011593936510250, 0⟩, ⟨256792801975551762504500, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨52525808788112620000000, 0⟩, ⟨52525815326196760000000, 0⟩)

def priceD6Chunk117_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk105 compactSamplesD6Chunk105_checked ⟨1, by decide⟩]

theorem priceD6Chunk117_ledger : (compactLinkedCheck geometryD6Chunk117 priceD6Chunk117_scores priceD6Chunk117 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk117) 146932807680000000000000 678050635140) = true := by decide +kernel

theorem priceD6Chunk117_checked : compactChargeCheck geometryD6Chunk117 priceD6Chunk117 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk117_ledger).1

theorem priceD6Chunk117_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk117) 146932807680000000000000 678050635140 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk117_ledger).2

end Goldbach.DS6.Finite
