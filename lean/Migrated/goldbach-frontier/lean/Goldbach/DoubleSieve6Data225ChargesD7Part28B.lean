import Goldbach.DoubleSieve6Data225GeometryD7Part28B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part78

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk137 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 683668827945540879910⟩, ⟨0, 683668764899567044000⟩)
  | .score3 => (⟨615302143760000000000, 0⟩, ⟨615302200501400000000, 0⟩)
  | .score4 => (⟨2713066848148597308000, 0⟩, ⟨2713067098339845329370, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨683668764899567044000, 0⟩, ⟨683668827945540879910, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨61530214376000000000, 0⟩, ⟨61530220050140000000, 0⟩)

def priceD7Chunk137_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk155 compactSamplesD7Chunk155_checked ⟨0, by decide⟩]

theorem priceD7Chunk137_ledger : (compactLinkedCheck geometryD7Chunk137 priceD7Chunk137_scores priceD7Chunk137 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk137) 9330821018910720000000000000000 3451086924796980) = true := by decide +kernel

theorem priceD7Chunk137_checked : compactChargeCheck geometryD7Chunk137 priceD7Chunk137 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk137_ledger).1

theorem priceD7Chunk137_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk137) 9330821018910720000000000000000 3451086924796980 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk137_ledger).2

end Goldbach.DS6.Finite
