import Goldbach.DoubleSieve6Data225GeometryD7Part24
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part66

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk116 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 34055421334400000000⟩, ⟨0, 34055416496640000000⟩)
  | .score2 => (⟨0, 223252128008845256800⟩, ⟨0, 223252096294651966080⟩)
  | .score3 => (⟨153249374234880000000, 0⟩, ⟨153249396004800000000, 0⟩)
  | .score4 => (⟨746583779412175039104, 0⟩, ⟨746583885468524255840, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨223252096294651966080, 0⟩, ⟨223252128008845256800, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨17027708248320000000, 0⟩, ⟨17027710667200000000, 0⟩)

def priceD7Chunk116_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk132 compactSamplesD7Chunk132_checked ⟨0, by decide⟩]

theorem priceD7Chunk116_ledger : (compactLinkedCheck geometryD7Chunk116 priceD7Chunk116_scores priceD7Chunk116 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk116) 9330821018910720000000000000000 954133418233800) = true := by decide +kernel

theorem priceD7Chunk116_checked : compactChargeCheck geometryD7Chunk116 priceD7Chunk116 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk116_ledger).1

theorem priceD7Chunk116_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk116) 9330821018910720000000000000000 954133418233800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk116_ledger).2

end Goldbach.DS6.Finite
