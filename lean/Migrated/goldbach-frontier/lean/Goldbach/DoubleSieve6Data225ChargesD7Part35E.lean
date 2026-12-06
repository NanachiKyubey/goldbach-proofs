import Goldbach.DoubleSieve6Data225GeometryD7Part35E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part97

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk175 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 124184829427160000000⟩, ⟨0, 124184761652370000000⟩)
  | .score2 => (⟨0, 2262922413190377505080⟩, ⟨0, 2262921178183718094810⟩)
  | .score3 => (⟨2111140948090290000000, 0⟩, ⟨2111142100261720000000, 0⟩)
  | .score4 => (⟨11013017931811915868562, 0⟩, ⟨11013023942251261753816, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2262921178183718094810, 0⟩, ⟨2262922413190377505080, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨248369523304740000000, 0⟩, ⟨248369658854320000000, 0⟩)

def priceD7Chunk175_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk194 compactSamplesD7Chunk194_checked ⟨0, by decide⟩]

theorem priceD7Chunk175_ledger : (compactLinkedCheck geometryD7Chunk175 priceD7Chunk175_scores priceD7Chunk175 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk175) 9330821018910720000000000000000 13856083654901040) = true := by decide +kernel

theorem priceD7Chunk175_checked : compactChargeCheck geometryD7Chunk175 priceD7Chunk175 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk175_ledger).1

theorem priceD7Chunk175_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk175) 9330821018910720000000000000000 13856083654901040 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk175_ledger).2

end Goldbach.DS6.Finite
