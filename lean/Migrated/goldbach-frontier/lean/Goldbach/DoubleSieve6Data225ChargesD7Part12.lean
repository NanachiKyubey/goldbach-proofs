import Goldbach.DoubleSieve6Data225GeometryD7Part12
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part32

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk056 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨26260423717240000000, 0⟩, ⟨26260431802880000000, 0⟩)
  | .score2 => (⟨0, 177987304727872942720⟩, ⟨0, 177987249925222270310⟩)
  | .score3 => (⟨216648495667230000000, 0⟩, ⟨216648562373760000000, 0⟩)
  | .score4 => (⟨685688708598788853302, 0⟩, ⟨685688919723792375424, 0⟩)
  | .residual1 => (⟨26260423717240000000, 0⟩, ⟨26260431802880000000, 0⟩)
  | .residual2 => (⟨177987249925222270310, 0⟩, ⟨177987304727872942720, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨13130211858620000000, 0⟩, ⟨13130215901440000000, 0⟩)

def priceD7Chunk056_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk064 compactSamplesD7Chunk064_checked ⟨0, by decide⟩]

theorem priceD7Chunk056_ledger : (compactLinkedCheck geometryD7Chunk056 priceD7Chunk056_scores priceD7Chunk056 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk056) 9330821018910720000000000000000 738567903276000) = true := by decide +kernel

theorem priceD7Chunk056_checked : compactChargeCheck geometryD7Chunk056 priceD7Chunk056 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk056_ledger).1

theorem priceD7Chunk056_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk056) 9330821018910720000000000000000 738567903276000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk056_ledger).2

end Goldbach.DS6.Finite
