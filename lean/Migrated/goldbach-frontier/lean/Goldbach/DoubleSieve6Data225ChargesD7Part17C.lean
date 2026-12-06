import Goldbach.DoubleSieve6Data225GeometryD7Part17C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part47

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk083 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 37534218214590000000⟩, ⟨0, 37534207631580000000⟩)
  | .score2 => (⟨0, 146429747409834351510⟩, ⟨0, 146429706123041796620⟩)
  | .score3 => (⟨91750285321640000000, 0⟩, ⟨91750311191220000000, 0⟩)
  | .score4 => (⟨431874996344781427548, 0⟩, ⟨431875118114699949054, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨146429706123041796620, 0⟩, ⟨146429747409834351510, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨8340935029240000000, 0⟩, ⟨8340937381020000000, 0⟩)

def priceD7Chunk083_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk093 compactSamplesD7Chunk093_checked ⟨0, by decide⟩]

theorem priceD7Chunk083_ledger : (compactLinkedCheck geometryD7Chunk083 priceD7Chunk083_scores priceD7Chunk083 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk083) 9330821018910720000000000000000 467809599883500) = true := by decide +kernel

theorem priceD7Chunk083_checked : compactChargeCheck geometryD7Chunk083 priceD7Chunk083 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk083_ledger).1

theorem priceD7Chunk083_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk083) 9330821018910720000000000000000 467809599883500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk083_ledger).2

end Goldbach.DS6.Finite
