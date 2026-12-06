import Goldbach.DoubleSieve6Data225GeometryD7Part28E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part79

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk140 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨32177022320000000, 0⟩, ⟨32177023760000000, 0⟩)
  | .score2 => (⟨0, 67929234216696818⟩, ⟨0, 67929231176698526⟩)
  | .score3 => (⟨108597450330000000, 0⟩, ⟨108597455190000000, 0⟩)
  | .score4 => (⟨358065070187656354, 0⟩, ⟨358065086211939022, 0⟩)
  | .residual1 => (⟨32177022320000000, 0⟩, ⟨32177023760000000, 0⟩)
  | .residual2 => (⟨67929231176698526, 0⟩, ⟨67929234216696818, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨8044255580000000, 0⟩, ⟨8044255940000000, 0⟩)

def priceD7Chunk140_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk158 compactSamplesD7Chunk158_checked ⟨0, by decide⟩]

theorem priceD7Chunk140_ledger : (compactLinkedCheck geometryD7Chunk140 priceD7Chunk140_scores priceD7Chunk140 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk140) 9330821018910720000000000000000 449981723520) = true := by decide +kernel

theorem priceD7Chunk140_checked : compactChargeCheck geometryD7Chunk140 priceD7Chunk140 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk140_ledger).1

theorem priceD7Chunk140_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk140) 9330821018910720000000000000000 449981723520 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk140_ledger).2

end Goldbach.DS6.Finite
