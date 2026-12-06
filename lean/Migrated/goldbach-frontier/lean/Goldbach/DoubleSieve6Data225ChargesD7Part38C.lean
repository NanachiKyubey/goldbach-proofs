import Goldbach.DoubleSieve6Data225GeometryD7Part38C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part104

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk188 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1690376570943240000000⟩, ⟨0, 1690376439718140000000⟩)
  | .score2 => (⟨0, 5384159787938530276972⟩, ⟨0, 5384159369962489474442⟩)
  | .score3 => (⟨3662482286055970000000, 0⟩, ⟨3662482570377020000000, 0⟩)
  | .score4 => (⟨24969940838390076758026, 0⟩, ⟨24969942776823970251116, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨5384159369962489474442, 0⟩, ⟨5384159787938530276972, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨563458813239380000000, 0⟩, ⟨563458856981080000000, 0⟩)

def priceD7Chunk188_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk207 compactSamplesD7Chunk207_checked ⟨0, by decide⟩]

theorem priceD7Chunk188_ledger : (compactLinkedCheck geometryD7Chunk188 priceD7Chunk188_scores priceD7Chunk188 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk188) 9330821018910720000000000000000 31253958376038720) = true := by decide +kernel

theorem priceD7Chunk188_checked : compactChargeCheck geometryD7Chunk188 priceD7Chunk188 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk188_ledger).1

theorem priceD7Chunk188_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk188) 9330821018910720000000000000000 31253958376038720 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk188_ledger).2

end Goldbach.DS6.Finite
