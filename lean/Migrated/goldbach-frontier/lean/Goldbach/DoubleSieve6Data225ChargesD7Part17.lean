import Goldbach.DoubleSieve6Data225GeometryD7Part17
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part46

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk081 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 30029259353940000000⟩, ⟨0, 30029249605560000000⟩)
  | .score2 => (⟨0, 814126283299862087940⟩, ⟨0, 814126019010547321560⟩)
  | .score3 => (⟨840818988955680000000, 0⟩, ⟨840819261910320000000, 0⟩)
  | .score4 => (⟨3136387684210791318552, 0⟩, ⟨3136388702374727301348, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨814126019010547321560, 0⟩, ⟨814126283299862087940, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨60058499211120000000, 0⟩, ⟨60058518707880000000, 0⟩)

def priceD7Chunk081_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk091 compactSamplesD7Chunk091_checked ⟨0, by decide⟩]

theorem priceD7Chunk081_ledger : (compactLinkedCheck geometryD7Chunk081 priceD7Chunk081_scores priceD7Chunk081 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk081) 9330821018910720000000000000000 3355645791582000) = true := by decide +kernel

theorem priceD7Chunk081_checked : compactChargeCheck geometryD7Chunk081 priceD7Chunk081 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk081_ledger).1

theorem priceD7Chunk081_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk081) 9330821018910720000000000000000 3355645791582000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk081_ledger).2

end Goldbach.DS6.Finite
