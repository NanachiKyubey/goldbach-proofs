import Goldbach.DoubleSieve6Data225GeometryD7Part13D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part38

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk065 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 489294906331540000000⟩, ⟨0, 489294598682200000000⟩)
  | .score2 => (⟨0, 1240826007390856495620⟩, ⟨0, 1240825227208399476600⟩)
  | .score3 => (⟨460512563465600000000, 0⟩, ⟨460512853017920000000, 0⟩)
  | .score4 => (⟨2954955038011426653560, 0⟩, ⟨2954956895971783506692, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1240825227208399476600, 0⟩, ⟨1240826007390856495620, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨57564070433200000000, 0⟩, ⟨57564106627240000000, 0⟩)

def priceD7Chunk065_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk075 compactSamplesD7Chunk075_checked ⟨0, by decide⟩]

theorem priceD7Chunk065_ledger : (compactLinkedCheck geometryD7Chunk065 priceD7Chunk065_scores priceD7Chunk065 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk065) 9330821018910720000000000000000 3222802582398000) = true := by decide +kernel

theorem priceD7Chunk065_checked : compactChargeCheck geometryD7Chunk065 priceD7Chunk065 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk065_ledger).1

theorem priceD7Chunk065_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk065) 9330821018910720000000000000000 3222802582398000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk065_ledger).2

end Goldbach.DS6.Finite
