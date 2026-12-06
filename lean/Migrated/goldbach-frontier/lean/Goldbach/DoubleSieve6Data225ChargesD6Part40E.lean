import Goldbach.DoubleSieve6Data225GeometryD6Part40E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part83

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk200 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 9383871434910356700000000⟩, ⟨0, 9383867163101136960000000⟩)
  | .score2 => (⟨0, 5097410091261462555570620⟩, ⟨0, 5097407770773210378824256⟩)
  | .score3 => (⟨1563977860516856160000000, 0⟩, ⟨1563978572485059450000000, 0⟩)
  | .score4 => (⟨5792508868338717503618016, 0⟩, ⟨5792511505257203146119570, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨5097407770773210378824256, 0⟩, ⟨5097410091261462555570620, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1042651907011237440000000, 0⟩, ⟨1042652381656706300000000, 0⟩)

def priceD6Chunk200_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk166 compactSamplesD6Chunk166_checked ⟨1, by decide⟩]

theorem priceD6Chunk200_ledger : (compactLinkedCheck geometryD6Chunk200 priceD6Chunk200_scores priceD6Chunk200 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk200) 146932807680000000000000 15683584225200) = true := by decide +kernel

theorem priceD6Chunk200_checked : compactChargeCheck geometryD6Chunk200 priceD6Chunk200 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk200_ledger).1

theorem priceD6Chunk200_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk200) 146932807680000000000000 15683584225200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk200_ledger).2

end Goldbach.DS6.Finite
