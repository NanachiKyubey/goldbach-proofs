import Goldbach.DoubleSieve6Data225GeometryD7Part39
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part105

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk191 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 997060251872580000000⟩, ⟨0, 997059958865220000000⟩)
  | .score2 => (⟨0, 3028107380575966936590⟩, ⟨0, 3028106490702212855310⟩)
  | .score3 => (⟨1994119917730440000000, 0⟩, ⟨1994120503745160000000, 0⟩)
  | .score4 => (⟨14736965389269990500662, 0⟩, ⟨14736969720041961361718, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3028106490702212855310, 0⟩, ⟨3028107380575966936590, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨332353319621740000000, 0⟩, ⟨332353417290860000000, 0⟩)

def priceD7Chunk191_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk210 compactSamplesD7Chunk210_checked ⟨0, by decide⟩]

theorem priceD7Chunk191_ledger : (compactLinkedCheck geometryD7Chunk191 priceD7Chunk191_scores priceD7Chunk191 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk191) 9330821018910720000000000000000 18443546603710200) = true := by decide +kernel

theorem priceD7Chunk191_checked : compactChargeCheck geometryD7Chunk191 priceD7Chunk191 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk191_ledger).1

theorem priceD7Chunk191_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk191) 9330821018910720000000000000000 18443546603710200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk191_ledger).2

end Goldbach.DS6.Finite
