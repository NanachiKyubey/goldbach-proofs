import Goldbach.DoubleSieve6Data225GeometryD7Part26B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part73

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk127 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 40171955995280000000⟩, ⟨0, 40171952405440000000⟩)
  | .score2 => (⟨0, 263349396683714788660⟩, ⟨0, 263349373150327509680⟩)
  | .score3 => (⟨180773785824480000000, 0⟩, ⟨180773801978760000000, 0⟩)
  | .score4 => (⟨880674240356992164784, 0⟩, ⟨880674319055671857908, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨263349373150327509680, 0⟩, ⟨263349396683714788660, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨20085976202720000000, 0⟩, ⟨20085977997640000000, 0⟩)

def priceD7Chunk127_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk145 compactSamplesD7Chunk145_checked ⟨0, by decide⟩]

theorem priceD7Chunk127_ledger : (compactLinkedCheck geometryD7Chunk127 priceD7Chunk127_scores priceD7Chunk127 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk127) 9330821018910720000000000000000 1126257746022360) = true := by decide +kernel

theorem priceD7Chunk127_checked : compactChargeCheck geometryD7Chunk127 priceD7Chunk127 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk127_ledger).1

theorem priceD7Chunk127_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk127) 9330821018910720000000000000000 1126257746022360 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk127_ledger).2

end Goldbach.DS6.Finite
