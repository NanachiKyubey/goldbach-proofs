import Goldbach.DoubleSieve6Data225GeometryD7Part05E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part17

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk025 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 3409072777027342938240⟩, ⟨0, 3409072551792927250560⟩)
  | .score3 => (⟨3287321029036800000000, 0⟩, ⟨3287321246227200000000, 0⟩)
  | .score4 => (⟨11396044020531413781888, 0⟩, ⟨11396044773457987540352, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3409072551792927250560, 0⟩, ⟨3409072777027342938240, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨219154735269120000000, 0⟩, ⟨219154749748480000000, 0⟩)

def priceD7Chunk025_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk033 compactSamplesD7Chunk033_checked ⟨0, by decide⟩]

theorem priceD7Chunk025_ledger : (compactLinkedCheck geometryD7Chunk025 priceD7Chunk025_scores priceD7Chunk025 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk025) 9330821018910720000000000000000 12287963393158320) = true := by decide +kernel

theorem priceD7Chunk025_checked : compactChargeCheck geometryD7Chunk025 priceD7Chunk025 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk025_ledger).1

theorem priceD7Chunk025_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk025) 9330821018910720000000000000000 12287963393158320 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk025_ledger).2

end Goldbach.DS6.Finite
