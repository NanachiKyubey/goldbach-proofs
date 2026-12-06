import Goldbach.DoubleSieve6Data225GeometryD7Part12E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part35

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk060 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨37835668317960000000, 0⟩, ⟨37835670912840000000, 0⟩)
  | .score2 => (⟨0, 60256777351503953070⟩, ⟨0, 60256773218919472830⟩)
  | .score3 => (⟨122965922033370000000, 0⟩, ⟨122965930466730000000, 0⟩)
  | .score4 => (⟨332113024458322016790, 0⟩, ⟨332113047235597619910, 0⟩)
  | .residual1 => (⟨37835668317960000000, 0⟩, ⟨37835670912840000000, 0⟩)
  | .residual2 => (⟨60256773218919472830, 0⟩, ⟨60256777351503953070, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨6305944719660000000, 0⟩, ⟨6305945152140000000, 0⟩)

def priceD7Chunk060_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk069 compactSamplesD7Chunk069_checked ⟨0, by decide⟩]

theorem priceD7Chunk060_ledger : (compactLinkedCheck geometryD7Chunk060 priceD7Chunk060_scores priceD7Chunk060 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk060) 9330821018910720000000000000000 352926380142000) = true := by decide +kernel

theorem priceD7Chunk060_checked : compactChargeCheck geometryD7Chunk060 priceD7Chunk060 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk060_ledger).1

theorem priceD7Chunk060_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk060) 9330821018910720000000000000000 352926380142000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk060_ledger).2

end Goldbach.DS6.Finite
