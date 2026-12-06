import Goldbach.DoubleSieve6Data225GeometryD6Part30D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part67

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk150 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2081051175065742040000000⟩, ⟨0, 2081050812676735060000000⟩)
  | .score2 => (⟨0, 1453432124076300061572328⟩, ⟨0, 1453431870979292901138892⟩)
  | .score3 => (⟨1337818349848603786046642, 0⟩, ⟨1337818582812960239060828, 0⟩)
  | .score4 => (⟨1453431841249995577185534, 0⟩, ⟨1453432094346997560633156, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1453431870979292901138892, 0⟩, ⟨1453432124076300061572328, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨29729297323953358, 0⟩, ⟨29729302500939172, 0⟩)
  | .rough => (⟨297292973239533580000000, 0⟩, ⟨297293025009391720000000, 0⟩)

def priceD6Chunk150_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk133 compactSamplesD6Chunk133_checked ⟨1, by decide⟩]

theorem priceD6Chunk150_ledger : (compactLinkedCheck geometryD6Chunk150 priceD6Chunk150_scores priceD6Chunk150 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk150) 146932807680000000000000 4274770046580) = true := by decide +kernel

theorem priceD6Chunk150_checked : compactChargeCheck geometryD6Chunk150 priceD6Chunk150 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk150_ledger).1

theorem priceD6Chunk150_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk150) 146932807680000000000000 4274770046580 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk150_ledger).2

end Goldbach.DS6.Finite
