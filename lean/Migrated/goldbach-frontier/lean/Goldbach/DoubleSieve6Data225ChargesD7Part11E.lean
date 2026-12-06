import Goldbach.DoubleSieve6Data225GeometryD7Part11E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part32

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk055 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨250766387823440000000, 0⟩, ⟨250766600710560000000, 0⟩)
  | .score2 => (⟨0, 724436529556052990820⟩, ⟨0, 724435914549086500930⟩)
  | .score3 => (⟨1128448745205480000000, 0⟩, ⟨1128449703197520000000, 0⟩)
  | .score4 => (⟨3287825337713679769998, 0⟩, ⟨3287828128899824309052, 0⟩)
  | .residual1 => (⟨250766387823440000000, 0⟩, ⟨250766600710560000000, 0⟩)
  | .residual2 => (⟨724435914549086500930, 0⟩, ⟨724436529556052990820, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨62691596955860000000, 0⟩, ⟨62691650177640000000, 0⟩)

def priceD7Chunk055_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk063 compactSamplesD7Chunk063_checked ⟨0, by decide⟩]

theorem priceD7Chunk055_ledger : (compactLinkedCheck geometryD7Chunk055 priceD7Chunk055_scores priceD7Chunk055 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk055) 9330821018910720000000000000000 3510444914363520) = true := by decide +kernel

theorem priceD7Chunk055_checked : compactChargeCheck geometryD7Chunk055 priceD7Chunk055 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk055_ledger).1

theorem priceD7Chunk055_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk055) 9330821018910720000000000000000 3510444914363520 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk055_ledger).2

end Goldbach.DS6.Finite
