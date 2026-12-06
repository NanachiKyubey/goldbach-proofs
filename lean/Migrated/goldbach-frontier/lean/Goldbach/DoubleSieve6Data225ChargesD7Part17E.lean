import Goldbach.DoubleSieve6Data225GeometryD7Part17E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part48

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk085 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 61472678315070000000⟩, ⟨0, 61472649603410000000⟩)
  | .score2 => (⟨0, 1666591990540372592070⟩, ⟨0, 1666591212135658454410⟩)
  | .score3 => (⟨1721234188895480000000, 0⟩, ⟨1721234992821960000000, 0⟩)
  | .score4 => (⟨6420475491876515806522, 0⟩, ⟨6420478490649312332694, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1666591212135658454410, 0⟩, ⟨1666591990540372592070, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨122945299206820000000, 0⟩, ⟨122945356630140000000, 0⟩)

def priceD7Chunk085_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk095 compactSamplesD7Chunk095_checked ⟨0, by decide⟩]

theorem priceD7Chunk085_ledger : (compactLinkedCheck geometryD7Chunk085 priceD7Chunk085_scores priceD7Chunk085 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk085) 9330821018910720000000000000000 6867969425887500) = true := by decide +kernel

theorem priceD7Chunk085_checked : compactChargeCheck geometryD7Chunk085 priceD7Chunk085 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk085_ledger).1

theorem priceD7Chunk085_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk085) 9330821018910720000000000000000 6867969425887500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk085_ledger).2

end Goldbach.DS6.Finite
