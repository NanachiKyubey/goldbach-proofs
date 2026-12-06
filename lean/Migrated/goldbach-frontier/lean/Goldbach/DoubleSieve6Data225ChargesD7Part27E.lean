import Goldbach.DoubleSieve6Data225GeometryD7Part27E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part77

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk135 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 42382694747075226246⟩, ⟨0, 42382671599920107438⟩)
  | .score3 => (⟨38511193075110000000, 0⟩, ⟨38511214107870000000, 0⟩)
  | .score4 => (⟨161627633185621239258, 0⟩, ⟨161627721458015489186, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨42382671599920107438, 0⟩, ⟨42382694747075226246, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3667732673820000000, 0⟩, ⟨3667734676940000000, 0⟩)

def priceD7Chunk135_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk153 compactSamplesD7Chunk153_checked ⟨0, by decide⟩]

theorem priceD7Chunk135_ledger : (compactLinkedCheck geometryD7Chunk135 priceD7Chunk135_scores priceD7Chunk135 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk135) 9330821018910720000000000000000 205458218549640) = true := by decide +kernel

theorem priceD7Chunk135_checked : compactChargeCheck geometryD7Chunk135 priceD7Chunk135 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk135_ledger).1

theorem priceD7Chunk135_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk135) 9330821018910720000000000000000 205458218549640 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk135_ledger).2

end Goldbach.DS6.Finite
