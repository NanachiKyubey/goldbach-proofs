import Goldbach.DoubleSieve6Data225GeometryD7Part06E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part19

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk030 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 436218099523360000000⟩, ⟨0, 436218053762080000000⟩)
  | .score2 => (⟨0, 1284419684042066551210⟩, ⟨0, 1284419549300548803130⟩)
  | .score3 => (⟨490745310482340000000, 0⟩, ⟨490745361963780000000, 0⟩)
  | .score4 => (⟨2786948130934863278286, 0⟩, ⟨2786948423298539346462, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1284419549300548803130, 0⟩, ⟨1284419684042066551210, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨54527256720260000000, 0⟩, ⟨54527262440420000000, 0⟩)

def priceD7Chunk030_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk038 compactSamplesD7Chunk038_checked ⟨0, by decide⟩]

theorem priceD7Chunk030_ledger : (compactLinkedCheck geometryD7Chunk030 priceD7Chunk030_scores priceD7Chunk030 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk030) 9330821018910720000000000000000 3071892414787560) = true := by decide +kernel

theorem priceD7Chunk030_checked : compactChargeCheck geometryD7Chunk030 priceD7Chunk030 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk030_ledger).1

theorem priceD7Chunk030_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk030) 9330821018910720000000000000000 3071892414787560 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk030_ledger).2

end Goldbach.DS6.Finite
