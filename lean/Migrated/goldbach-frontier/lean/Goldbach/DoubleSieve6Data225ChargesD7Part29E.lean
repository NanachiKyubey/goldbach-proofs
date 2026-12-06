import Goldbach.DoubleSieve6Data225GeometryD7Part29E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part82

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk145 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨136467609085200000000, 0⟩, ⟨136467624601440000000, 0⟩)
  | .score2 => (⟨0, 126358805779232022216⟩, ⟨0, 126358791412355172780⟩)
  | .score3 => (⟨307052120441700000000, 0⟩, ⟨307052155353240000000, 0⟩)
  | .score4 => (⟨1019219694832352240060, 0⟩, ⟨1019219810716681889832, 0⟩)
  | .residual1 => (⟨136467609085200000000, 0⟩, ⟨136467624601440000000, 0⟩)
  | .residual2 => (⟨126358791412355172780, 0⟩, ⟨126358805779232022216, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨22744601514200000000, 0⟩, ⟨22744604100240000000, 0⟩)

def priceD7Chunk145_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk163 compactSamplesD7Chunk163_checked ⟨0, by decide⟩]

theorem priceD7Chunk145_ledger : (compactLinkedCheck geometryD7Chunk145 priceD7Chunk145_scores priceD7Chunk145 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk145) 9330821018910720000000000000000 1272487923602000) = true := by decide +kernel

theorem priceD7Chunk145_checked : compactChargeCheck geometryD7Chunk145 priceD7Chunk145 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk145_ledger).1

theorem priceD7Chunk145_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk145) 9330821018910720000000000000000 1272487923602000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk145_ledger).2

end Goldbach.DS6.Finite
