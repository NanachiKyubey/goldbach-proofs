import Goldbach.DoubleSieve6Data225GeometryD7Part21C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part57

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk103 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨1077007822660000000, 0⟩, ⟨1077009653300000000, 0⟩)
  | .score2 => (⟨0, 10291420131095641650⟩, ⟨0, 10291402638322674330⟩)
  | .score3 => (⟨15616613428570000000, 0⟩, ⟨15616639972850000000, 0⟩)
  | .score4 => (⟨56722401043847136290, 0⟩, ⟨56722497457535191450, 0⟩)
  | .residual1 => (⟨1077007822660000000, 0⟩, ⟨1077009653300000000, 0⟩)
  | .residual2 => (⟨10291402638322674330, 0⟩, ⟨10291420131095641650, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1077007822660000000, 0⟩, ⟨1077009653300000000, 0⟩)

def priceD7Chunk103_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk113 compactSamplesD7Chunk113_checked ⟨0, by decide⟩]

theorem priceD7Chunk103_ledger : (compactLinkedCheck geometryD7Chunk103 priceD7Chunk103_scores priceD7Chunk103 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk103) 9330821018910720000000000000000 59769456768000) = true := by decide +kernel

theorem priceD7Chunk103_checked : compactChargeCheck geometryD7Chunk103 priceD7Chunk103 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk103_ledger).1

theorem priceD7Chunk103_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk103) 9330821018910720000000000000000 59769456768000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk103_ledger).2

end Goldbach.DS6.Finite
