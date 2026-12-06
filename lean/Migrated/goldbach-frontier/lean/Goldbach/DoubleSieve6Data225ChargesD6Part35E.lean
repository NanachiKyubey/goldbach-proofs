import Goldbach.DoubleSieve6Data225GeometryD6Part35E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part77

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk175 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 5246366963197146920000000⟩, ⟨0, 5246364530200070760000000⟩)
  | .score2 => (⟨0, 3497576876225972324407312⟩, ⟨0, 3497575254228431321889936⟩)
  | .score3 => (⟨1998615009158460001904088, 0⟩, ⟨1998615936014465843836696, 0⟩)
  | .score4 => (⟨3664126417552227485380764, 0⟩, ⟨3664128116787728424774588, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3497575254228431321889936, 0⟩, ⟨3497576876225972324407312, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨749480647171438680000000, 0⟩, ⟨749480994742449560000000, 0⟩)

def priceD6Chunk175_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk153 compactSamplesD6Chunk153_checked ⟨1, by decide⟩]

theorem priceD6Chunk175_ledger : (compactLinkedCheck geometryD6Chunk175 priceD6Chunk175_scores priceD6Chunk175 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk175) 146932807680000000000000 10733112813600) = true := by decide +kernel

theorem priceD6Chunk175_checked : compactChargeCheck geometryD6Chunk175 priceD6Chunk175 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk175_ledger).1

theorem priceD6Chunk175_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk175) 146932807680000000000000 10733112813600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk175_ledger).2

end Goldbach.DS6.Finite
