import Goldbach.DoubleSieve6Data225GeometryD7Part22B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part62
import Goldbach.DoubleSieve6Data225SamplesD7Part63

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk109 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2804996719720000000⟩, ⟨0, 2804991591640000000⟩)
  | .score2 => (⟨0, 42923091191307178546⟩, ⟨0, 42923015178863412614⟩)
  | .score3 => (⟨35545647815760000000, 0⟩, ⟨35545710527560000000, 0⟩)
  | .score4 => (⟨143790118883026529318, 0⟩, ⟨143790373061219091938, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨42923015178863412614, 0⟩, ⟨42923091191307178546, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3273860131260000000, 0⟩, ⟨3273865918900000000, 0⟩)

def priceD7Chunk109_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk123 compactSamplesD7Chunk123_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk124 compactSamplesD7Chunk124_checked ⟨0, by decide⟩]

theorem priceD7Chunk109_ledger : (compactLinkedCheck geometryD7Chunk109 priceD7Chunk109_scores priceD7Chunk109 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk109) 9330821018910720000000000000000 182794715737200) = true := by decide +kernel

theorem priceD7Chunk109_checked : compactChargeCheck geometryD7Chunk109 priceD7Chunk109 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk109_ledger).1

theorem priceD7Chunk109_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk109) 9330821018910720000000000000000 182794715737200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk109_ledger).2

def priceD7Chunk110 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 10551515000000000⟩, ⟨0, 10551514720000000⟩)
  | .score2 => (⟨0, 36345513795453160⟩, ⟨0, 36345512831008994⟩)
  | .score3 => (⟨18089620470000000, 0⟩, ⟨18089620950000000, 0⟩)
  | .score4 => (⟨98354202662668886, 0⟩, ⟨98354205272509660, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨36345512831008994, 0⟩, ⟨36345513795453160, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨2261152740000000, 0⟩, ⟨2261152800000000, 0⟩)

def priceD7Chunk110_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk125 compactSamplesD7Chunk125_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk126 compactSamplesD7Chunk126_checked ⟨0, by decide⟩]

theorem priceD7Chunk110_ledger : (compactLinkedCheck geometryD7Chunk110 priceD7Chunk110_scores priceD7Chunk110 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk110) 9330821018910720000000000000000 126557359740) = true := by decide +kernel

theorem priceD7Chunk110_checked : compactChargeCheck geometryD7Chunk110 priceD7Chunk110 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk110_ledger).1

theorem priceD7Chunk110_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk110) 9330821018910720000000000000000 126557359740 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk110_ledger).2

end Goldbach.DS6.Finite
