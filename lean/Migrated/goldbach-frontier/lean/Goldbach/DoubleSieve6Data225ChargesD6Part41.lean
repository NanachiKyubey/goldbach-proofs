import Goldbach.DoubleSieve6Data225GeometryD6Part41
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part84

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk201 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3744839579199402780000000⟩, ⟨0, 3744838686575106540000000⟩)
  | .score2 => (⟨0, 2034233225974362482074108⟩, ⟨0, 2034232741092176390784844⟩)
  | .score3 => (⟨901535211621127970184396, 0⟩, ⟨901535426512155638152572, 0⟩)
  | .score4 => (⟨2126697842991283277789570, 0⟩, ⟨2126698349913563327020490, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2034232741092176390784844, 0⟩, ⟨2034233225974362482074108, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨416093187397234060000000, 0⟩, ⟨416093286577711420000000, 0⟩)

def priceD6Chunk201_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk167 compactSamplesD6Chunk167_checked ⟨0, by decide⟩]

theorem priceD6Chunk201_ledger : (compactLinkedCheck geometryD6Chunk201 priceD6Chunk201_scores priceD6Chunk201 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk201) 146932807680000000000000 6215564926890) = true := by decide +kernel

theorem priceD6Chunk201_checked : compactChargeCheck geometryD6Chunk201 priceD6Chunk201 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk201_ledger).1

theorem priceD6Chunk201_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk201) 146932807680000000000000 6215564926890 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk201_ledger).2

end Goldbach.DS6.Finite
