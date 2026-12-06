import Goldbach.DoubleSieve6Data225GeometryD6Part54C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part113

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk268 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2521784094654389600000000⟩, ⟨0, 2521782561849911800000000⟩)
  | .score2 => (⟨0, 896634002924161249071632⟩, ⟨0, 896633457927221367011956⟩)
  | .score3 => (⟨504356461934331123001764, 0⟩, ⟨504356768495196026912208, 0⟩)
  | .score4 => (⟨1008712848215185390506174, 0⟩, ⟨1008713461336869214192728, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨896633457927221367011956, 0⟩, ⟨896634002924161249071632, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨252178256184991180000000, 0⟩, ⟨252178409465438960000000, 0⟩)

def priceD6Chunk268_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk226 compactSamplesD6Chunk226_checked ⟨0, by decide⟩]

theorem priceD6Chunk268_ledger : (compactLinkedCheck geometryD6Chunk268 priceD6Chunk268_scores priceD6Chunk268 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk268) 146932807680000000000000 3856217016600) = true := by decide +kernel

theorem priceD6Chunk268_checked : compactChargeCheck geometryD6Chunk268 priceD6Chunk268 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk268_ledger).1

theorem priceD6Chunk268_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk268) 146932807680000000000000 3856217016600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk268_ledger).2

end Goldbach.DS6.Finite
