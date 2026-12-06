import Goldbach.DoubleSieve6Data225GeometryD6Part17B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part35

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk082 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2218465026708632800000000⟩, ⟨0, 2218464717683430160000000⟩)
  | .score2 => (⟨0, 1831113490264214703768480⟩, ⟨0, 1831113235195863130401456⟩)
  | .score3 => (⟨633847062195265760000000, 0⟩, ⟨633847150488180800000000, 0⟩)
  | .score4 => (⟨2112822695521469606312320, 0⟩, ⟨2112822989831068682425600, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1831113235195863130401456, 0⟩, ⟨1831113490264214703768480, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨316923531097632880000000, 0⟩, ⟨316923575244090400000000, 0⟩)

def priceD6Chunk082_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk069 compactSamplesD6Chunk069_checked ⟨1, by decide⟩]

theorem priceD6Chunk082_ledger : (compactLinkedCheck geometryD6Chunk082 priceD6Chunk082_scores priceD6Chunk082 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk082) 146932807680000000000000 4436605353600) = true := by decide +kernel

theorem priceD6Chunk082_checked : compactChargeCheck geometryD6Chunk082 priceD6Chunk082 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk082_ledger).1

theorem priceD6Chunk082_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk082) 146932807680000000000000 4436605353600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk082_ledger).2

end Goldbach.DS6.Finite
