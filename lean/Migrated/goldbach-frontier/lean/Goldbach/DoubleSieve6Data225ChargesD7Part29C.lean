import Goldbach.DoubleSieve6Data225GeometryD7Part29C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part81

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk143 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨285891023367520000000, 0⟩, ⟨285891093214800000000, 0⟩)
  | .score2 => (⟨0, 508250502812967544050⟩, ⟨0, 508250378640105840220⟩)
  | .score3 => (⟨857673070102560000000, 0⟩, ⟨857673279644400000000, 0⟩)
  | .score4 => (⟨3186918515334231104948, 0⟩, ⟨3186919293944161755270, 0⟩)
  | .residual1 => (⟨285891023367520000000, 0⟩, ⟨285891093214800000000, 0⟩)
  | .residual2 => (⟨508250378640105840220, 0⟩, ⟨508250502812967544050, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨71472755841880000000, 0⟩, ⟨71472773303700000000, 0⟩)

def priceD7Chunk143_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk161 compactSamplesD7Chunk161_checked ⟨0, by decide⟩]

theorem priceD7Chunk143_ledger : (compactLinkedCheck geometryD7Chunk143 priceD7Chunk143_scores priceD7Chunk143 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk143) 9330821018910720000000000000000 4006389860282880) = true := by decide +kernel

theorem priceD7Chunk143_checked : compactChargeCheck geometryD7Chunk143 priceD7Chunk143 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk143_ledger).1

theorem priceD7Chunk143_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk143) 9330821018910720000000000000000 4006389860282880 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk143_ledger).2

end Goldbach.DS6.Finite
