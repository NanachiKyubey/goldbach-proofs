import Goldbach.DoubleSieve6Data225GeometryD7Part14C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part40

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk069 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 133316761241820000000⟩, ⟨0, 133316724682050000000⟩)
  | .score2 => (⟨0, 401089639532439034140⟩, ⟨0, 401089529540680802850⟩)
  | .score3 => (⟨194847520689150000000, 0⟩, ⟨194847574122660000000, 0⟩)
  | .score4 => (⟨1057417917731754124350, 0⟩, ⟨1057418207710044232740, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨401089529540680802850, 0⟩, ⟨401089639532439034140, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨20510265335700000000, 0⟩, ⟨20510270960280000000, 0⟩)

def priceD7Chunk069_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk079 compactSamplesD7Chunk079_checked ⟨0, by decide⟩]

theorem priceD7Chunk069_ledger : (compactLinkedCheck geometryD7Chunk069 priceD7Chunk069_scores priceD7Chunk069 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk069) 9330821018910720000000000000000 1150244823514500) = true := by decide +kernel

theorem priceD7Chunk069_checked : compactChargeCheck geometryD7Chunk069 priceD7Chunk069 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk069_ledger).1

theorem priceD7Chunk069_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk069) 9330821018910720000000000000000 1150244823514500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk069_ledger).2

end Goldbach.DS6.Finite
