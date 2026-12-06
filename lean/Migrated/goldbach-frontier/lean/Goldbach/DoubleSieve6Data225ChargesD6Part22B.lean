import Goldbach.DoubleSieve6Data225GeometryD6Part22B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part48

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk108 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 87321348940959131038250⟩, ⟨0, 87321334301205067838250⟩)
  | .score3 => (⟨107167122542138760000000, 0⟩, ⟨107167140509114760000000, 0⟩)
  | .score4 => (⟨133625722379808649630806, 0⟩, ⟨133625744782669620696406, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨87321334301205067838250, 0⟩, ⟨87321348940959131038250, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨17861187090356460000000, 0⟩, ⟨17861190084852460000000, 0⟩)

def priceD6Chunk108_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk095 compactSamplesD6Chunk095_checked ⟨1, by decide⟩]

theorem priceD6Chunk108_ledger : (compactLinkedCheck geometryD6Chunk108 priceD6Chunk108_scores priceD6Chunk108 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk108) 146932807680000000000000 232646279850) = true := by decide +kernel

theorem priceD6Chunk108_checked : compactChargeCheck geometryD6Chunk108 priceD6Chunk108 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk108_ledger).1

theorem priceD6Chunk108_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk108) 146932807680000000000000 232646279850 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk108_ledger).2

end Goldbach.DS6.Finite
