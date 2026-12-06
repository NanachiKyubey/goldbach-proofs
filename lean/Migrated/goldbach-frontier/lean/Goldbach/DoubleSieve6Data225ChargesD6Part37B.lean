import Goldbach.DoubleSieve6Data225GeometryD6Part37B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part79

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk182 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 12084485762819416640000000⟩, ⟨0, 12084482675751531200000000⟩)
  | .score2 => (⟨0, 7049281146155603189773616⟩, ⟨0, 7049279345366569312219280⟩)
  | .score3 => (⟨2014080395606577384368620, 0⟩, ⟨2014080910117878761585764, 0⟩)
  | .score4 => (⟨7720639275827383844483300, 0⟩, ⟨7720641248120133396645260, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨7049279345366569312219280, 0⟩, ⟨7049281146155603189773616, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1510560334468941400000000, 0⟩, ⟨1510560720352427080000000, 0⟩)

def priceD6Chunk182_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk157 compactSamplesD6Chunk157_checked ⟨1, by decide⟩]

theorem priceD6Chunk182_ledger : (compactLinkedCheck geometryD6Chunk182 priceD6Chunk182_scores priceD6Chunk182 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk182) 146932807680000000000000 21828332885040) = true := by decide +kernel

theorem priceD6Chunk182_checked : compactChargeCheck geometryD6Chunk182 priceD6Chunk182 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk182_ledger).1

theorem priceD6Chunk182_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk182) 146932807680000000000000 21828332885040 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk182_ledger).2

end Goldbach.DS6.Finite
