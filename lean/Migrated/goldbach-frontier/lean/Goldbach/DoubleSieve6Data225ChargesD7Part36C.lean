import Goldbach.DoubleSieve6Data225GeometryD7Part36C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part99

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk179 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨339863626449180000000, 0⟩, ⟨339863827464480000000, 0⟩)
  | .score2 => (⟨0, 1611205248398361498080⟩, ⟨0, 1611204295437557211780⟩)
  | .score3 => (⟨2152469634178140000000, 0⟩, ⟨2152470907275040000000, 0⟩)
  | .score4 => (⟨10102848943968917391852, 0⟩, ⟨10102854919386859418272, 0⟩)
  | .residual1 => (⟨339863626449180000000, 0⟩, ⟨339863827464480000000, 0⟩)
  | .residual2 => (⟨1611204295437557211780, 0⟩, ⟨1611205248398361498080, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨226575750966120000000, 0⟩, ⟨226575884976320000000, 0⟩)

def priceD7Chunk179_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk198 compactSamplesD7Chunk198_checked ⟨0, by decide⟩]

theorem priceD7Chunk179_ledger : (compactLinkedCheck geometryD7Chunk179 priceD7Chunk179_scores priceD7Chunk179 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk179) 9330821018910720000000000000000 12635141370967500) = true := by decide +kernel

theorem priceD7Chunk179_checked : compactChargeCheck geometryD7Chunk179 priceD7Chunk179 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk179_ledger).1

theorem priceD7Chunk179_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk179) 9330821018910720000000000000000 12635141370967500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk179_ledger).2

end Goldbach.DS6.Finite
