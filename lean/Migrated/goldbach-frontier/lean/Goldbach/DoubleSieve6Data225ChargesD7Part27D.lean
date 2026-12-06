import Goldbach.DoubleSieve6Data225GeometryD7Part27D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part76

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk134 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 33467970314280000000⟩, ⟨0, 33467965720720000000⟩)
  | .score2 => (⟨0, 219401061564681775410⟩, ⟨0, 219401031451354588340⟩)
  | .score3 => (⟨150605845743240000000, 0⟩, ⟨150605866414260000000, 0⟩)
  | .score4 => (⟨733705322308347224692, 0⟩, ⟨733705423011193895058, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨219401031451354588340, 0⟩, ⟨219401061564681775410, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨16733982860360000000, 0⟩, ⟨16733985157140000000, 0⟩)

def priceD7Chunk134_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk152 compactSamplesD7Chunk152_checked ⟨0, by decide⟩]

theorem priceD7Chunk134_ledger : (compactLinkedCheck geometryD7Chunk134 priceD7Chunk134_scores priceD7Chunk134 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk134) 9330821018910720000000000000000 938925353773260) = true := by decide +kernel

theorem priceD7Chunk134_checked : compactChargeCheck geometryD7Chunk134 priceD7Chunk134 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk134_ledger).1

theorem priceD7Chunk134_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk134) 9330821018910720000000000000000 938925353773260 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk134_ledger).2

end Goldbach.DS6.Finite
