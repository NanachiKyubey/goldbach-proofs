import Goldbach.DoubleSieve6Data225GeometryD7Part33
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part90

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk161 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 588746401798680000000⟩, ⟨0, 588746285969850000000⟩)
  | .score2 => (⟨0, 1715359283438730008760⟩, ⟨0, 1715358945962257586450⟩)
  | .score3 => (⟨850411301956450000000, 0⟩, ⟨850411469264760000000, 0⟩)
  | .score4 => (⟨5736381365193324561010, 0⟩, ⟨5736382493758137279288, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1715358945962257586450, 0⟩, ⟨1715359283438730008760, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨130832507993300000000, 0⟩, ⟨130832533733040000000, 0⟩)

def priceD7Chunk161_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk180 compactSamplesD7Chunk180_checked ⟨0, by decide⟩]

theorem priceD7Chunk161_ledger : (compactLinkedCheck geometryD7Chunk161 priceD7Chunk161_scores priceD7Chunk161 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk161) 9330821018910720000000000000000 7308046851227640) = true := by decide +kernel

theorem priceD7Chunk161_checked : compactChargeCheck geometryD7Chunk161 priceD7Chunk161 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk161_ledger).1

theorem priceD7Chunk161_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk161) 9330821018910720000000000000000 7308046851227640 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk161_ledger).2

end Goldbach.DS6.Finite
