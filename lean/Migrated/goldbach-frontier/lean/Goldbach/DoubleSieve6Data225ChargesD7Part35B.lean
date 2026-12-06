import Goldbach.DoubleSieve6Data225GeometryD7Part35B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part96

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk172 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 144627061138180000000⟩, ⟨0, 144627022215410000000⟩)
  | .score2 => (⟨0, 2763982488446581846724⟩, ⟨0, 2763981744589562038738⟩)
  | .score3 => (⟨2603286399877380000000, 0⟩, ⟨2603287100487240000000, 0⟩)
  | .score4 => (⟨12818428263068368594514, 0⟩, ⟨12818431712829882053572, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2763981744589562038738, 0⟩, ⟨2763982488446581846724, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨289254044430820000000, 0⟩, ⟨289254122276360000000, 0⟩)

def priceD7Chunk172_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk191 compactSamplesD7Chunk191_checked ⟨0, by decide⟩]

theorem priceD7Chunk172_ledger : (compactLinkedCheck geometryD7Chunk172 priceD7Chunk172_scores priceD7Chunk172 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk172) 9330821018910720000000000000000 16124356008237960) = true := by decide +kernel

theorem priceD7Chunk172_checked : compactChargeCheck geometryD7Chunk172 priceD7Chunk172 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk172_ledger).1

theorem priceD7Chunk172_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk172) 9330821018910720000000000000000 16124356008237960 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk172_ledger).2

end Goldbach.DS6.Finite
