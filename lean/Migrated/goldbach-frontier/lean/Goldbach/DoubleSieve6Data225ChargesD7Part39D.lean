import Goldbach.DoubleSieve6Data225GeometryD7Part39D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part107

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk194 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨298621718097240000000, 0⟩, ⟨298621746993140000000, 0⟩)
  | .score2 => (⟨0, 2057170604775264955074⟩, ⟨0, 2057170405714758889884⟩)
  | .score3 => (⟨2986217180972400000000, 0⟩, ⟨2986217469931400000000, 0⟩)
  | .score4 => (⟨13358579324035528682940, 0⟩, ⟨13358580616668143447090, 0⟩)
  | .residual1 => (⟨298621718097240000000, 0⟩, ⟨298621746993140000000, 0⟩)
  | .residual2 => (⟨2057170405714758889884, 0⟩, ⟨2057170604775264955074, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨298621718097240000000, 0⟩, ⟨298621746993140000000, 0⟩)

def priceD7Chunk194_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk213 compactSamplesD7Chunk213_checked ⟨0, by decide⟩]

theorem priceD7Chunk194_ledger : (compactLinkedCheck geometryD7Chunk194 priceD7Chunk194_scores priceD7Chunk194 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk194) 9330821018910720000000000000000 16544150605017000) = true := by decide +kernel

theorem priceD7Chunk194_checked : compactChargeCheck geometryD7Chunk194 priceD7Chunk194 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk194_ledger).1

theorem priceD7Chunk194_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk194) 9330821018910720000000000000000 16544150605017000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk194_ledger).2

end Goldbach.DS6.Finite
