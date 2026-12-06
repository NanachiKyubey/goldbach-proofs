import Goldbach.DoubleSieve6Data225GeometryD7Part24C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part67

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk118 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 957921753941196025150⟩, ⟨0, 957921647270129182550⟩)
  | .score3 => (⟨862129840327000000000, 0⟩, ⟨862129936331000000000, 0⟩)
  | .score4 => (⟨3801410270241421127850, 0⟩, ⟨3801410693554215226050, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨957921647270129182550, 0⟩, ⟨957921753941196025150, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨86212984032700000000, 0⟩, ⟨86212993633100000000, 0⟩)

def priceD7Chunk118_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk134 compactSamplesD7Chunk134_checked ⟨0, by decide⟩]

theorem priceD7Chunk118_ledger : (compactLinkedCheck geometryD7Chunk118 priceD7Chunk118_scores priceD7Chunk118 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk118) 9330821018910720000000000000000 4830514811854200) = true := by decide +kernel

theorem priceD7Chunk118_checked : compactChargeCheck geometryD7Chunk118 priceD7Chunk118 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk118_ledger).1

theorem priceD7Chunk118_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk118) 9330821018910720000000000000000 4830514811854200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk118_ledger).2

end Goldbach.DS6.Finite
