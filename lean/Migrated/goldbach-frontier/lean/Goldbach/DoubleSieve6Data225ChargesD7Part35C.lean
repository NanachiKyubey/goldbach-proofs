import Goldbach.DoubleSieve6Data225GeometryD7Part35C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part96

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk173 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨296830636665810000000, 0⟩, ⟨296830739139840000000, 0⟩)
  | .score2 => (⟨0, 1583096345342830695168⟩, ⟨0, 1583095798814991780462⟩)
  | .score3 => (⟨2077814456660670000000, 0⟩, ⟨2077815173978880000000, 0⟩)
  | .score4 => (⟨8813433899094277141546, 0⟩, ⟨8813436941731991103744, 0⟩)
  | .residual1 => (⟨296830636665810000000, 0⟩, ⟨296830739139840000000, 0⟩)
  | .residual2 => (⟨1583095798814991780462, 0⟩, ⟨1583096345342830695168, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨197887091110540000000, 0⟩, ⟨197887159426560000000, 0⟩)

def priceD7Chunk173_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk192 compactSamplesD7Chunk192_checked ⟨0, by decide⟩]

theorem priceD7Chunk173_ledger : (compactLinkedCheck geometryD7Chunk173 priceD7Chunk173_scores priceD7Chunk173 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk173) 9330821018910720000000000000000 11019843142077420) = true := by decide +kernel

theorem priceD7Chunk173_checked : compactChargeCheck geometryD7Chunk173 priceD7Chunk173 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk173_ledger).1

theorem priceD7Chunk173_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk173) 9330821018910720000000000000000 11019843142077420 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk173_ledger).2

end Goldbach.DS6.Finite
