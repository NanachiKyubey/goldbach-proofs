import Goldbach.DoubleSieve6Data225GeometryD7Part18C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part49

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk088 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨71229068295300000000, 0⟩, ⟨71229085049460000000, 0⟩)
  | .score2 => (⟨0, 548727526238553351820⟩, ⟨0, 548727397169525375100⟩)
  | .score3 => (⟨736033705718100000000, 0⟩, ⟨736033878844420000000, 0⟩)
  | .score4 => (⟨2490378794975382565860, 0⟩, ⟨2490379380750344813652, 0⟩)
  | .residual1 => (⟨71229068295300000000, 0⟩, ⟨71229085049460000000, 0⟩)
  | .residual2 => (⟨548727397169525375100, 0⟩, ⟨548727526238553351820, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨47486045530200000000, 0⟩, ⟨47486056699640000000, 0⟩)

def priceD7Chunk088_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk098 compactSamplesD7Chunk098_checked ⟨0, by decide⟩]

theorem priceD7Chunk088_ledger : (compactLinkedCheck geometryD7Chunk088 priceD7Chunk088_scores priceD7Chunk088 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk088) 9330821018910720000000000000000 2648768208376500) = true := by decide +kernel

theorem priceD7Chunk088_checked : compactChargeCheck geometryD7Chunk088 priceD7Chunk088 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk088_ledger).1

theorem priceD7Chunk088_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk088) 9330821018910720000000000000000 2648768208376500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk088_ledger).2

end Goldbach.DS6.Finite
