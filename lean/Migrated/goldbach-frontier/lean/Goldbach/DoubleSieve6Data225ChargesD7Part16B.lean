import Goldbach.DoubleSieve6Data225GeometryD7Part16B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part44

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk077 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 205701078582150000000⟩, ⟨0, 205701009624650000000⟩)
  | .score2 => (⟨0, 1279917406315641089430⟩, ⟨0, 1279916977246891647930⟩)
  | .score3 => (⟨1028505048123250000000, 0⟩, ⟨1028505392910750000000, 0⟩)
  | .score4 => (⟨4278580169160641116414, 0⟩, ⟨4278581603476362528114, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1279916977246891647930, 0⟩, ⟨1279917406315641089430, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨82280403849860000000, 0⟩, ⟨82280431432860000000, 0⟩)

def priceD7Chunk077_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk087 compactSamplesD7Chunk087_checked ⟨0, by decide⟩]

theorem priceD7Chunk077_ledger : (compactLinkedCheck geometryD7Chunk077 priceD7Chunk077_scores priceD7Chunk077 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk077) 9330821018910720000000000000000 4600979294058000) = true := by decide +kernel

theorem priceD7Chunk077_checked : compactChargeCheck geometryD7Chunk077 priceD7Chunk077 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk077_ledger).1

theorem priceD7Chunk077_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk077) 9330821018910720000000000000000 4600979294058000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk077_ledger).2

end Goldbach.DS6.Finite
