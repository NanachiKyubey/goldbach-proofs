import Goldbach.DoubleSieve6Data225GeometryD7Part10
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part27

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk046 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 868830319979476458660⟩, ⟨0, 868830191765962572510⟩)
  | .score3 => (⟨837800814345300000000, 0⟩, ⟨837800937979800000000, 0⟩)
  | .score4 => (⟨2904375592277825007498, 0⟩, ⟨2904376020877341760268, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨868830191765962572510, 0⟩, ⟨868830319979476458660, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨55853387623020000000, 0⟩, ⟨55853395865320000000, 0⟩)

def priceD7Chunk046_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk054 compactSamplesD7Chunk054_checked ⟨0, by decide⟩]

theorem priceD7Chunk046_ledger : (compactLinkedCheck geometryD7Chunk046 priceD7Chunk046_scores priceD7Chunk046 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk046) 9330821018910720000000000000000 3139133983902000) = true := by decide +kernel

theorem priceD7Chunk046_checked : compactChargeCheck geometryD7Chunk046 priceD7Chunk046 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk046_ledger).1

theorem priceD7Chunk046_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk046) 9330821018910720000000000000000 3139133983902000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk046_ledger).2

end Goldbach.DS6.Finite
