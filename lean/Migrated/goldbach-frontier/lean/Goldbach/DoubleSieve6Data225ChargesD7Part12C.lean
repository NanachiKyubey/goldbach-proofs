import Goldbach.DoubleSieve6Data225GeometryD7Part12C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part33
import Goldbach.DoubleSieve6Data225SamplesD7Part34

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk058 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨241537847476560000000, 0⟩, ⟨241538096682080000000, 0⟩)
  | .score2 => (⟨0, 392926846371590936620⟩, ⟨0, 392926449394565390460⟩)
  | .score3 => (⟨792958442141220000000, 0⟩, ⟨792959252150160000000, 0⟩)
  | .score4 => (⟨2147761319959854739724, 0⟩, ⟨2147763507745574635764, 0⟩)
  | .residual1 => (⟨241537847476560000000, 0⟩, ⟨241538096682080000000, 0⟩)
  | .residual2 => (⟨392926449394565390460, 0⟩, ⟨392926846371590936620, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨40787003768920000000, 0⟩, ⟨40787045309240000000, 0⟩)

def priceD7Chunk058_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk066 compactSamplesD7Chunk066_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk067 compactSamplesD7Chunk067_checked ⟨0, by decide⟩]

theorem priceD7Chunk058_ledger : (compactLinkedCheck geometryD7Chunk058 priceD7Chunk058_scores priceD7Chunk058 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk058) 9330821018910720000000000000000 2283963495206400) = true := by decide +kernel

theorem priceD7Chunk058_checked : compactChargeCheck geometryD7Chunk058 priceD7Chunk058 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk058_ledger).1

theorem priceD7Chunk058_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk058) 9330821018910720000000000000000 2283963495206400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk058_ledger).2

end Goldbach.DS6.Finite
