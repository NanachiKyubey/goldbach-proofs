import Goldbach.DoubleSieve6Data225GeometryD7Part12D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part34

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk059 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨20334060721280000000, 0⟩, ⟨20334070794560000000, 0⟩)
  | .score2 => (⟨0, 58742845484278301320⟩, ⟨0, 58742816383704366160⟩)
  | .score3 => (⟨91503273245760000000, 0⟩, ⟨91503318575520000000, 0⟩)
  | .score4 => (⟨266602077887344892976, 0⟩, ⟨266602209959212679352, 0⟩)
  | .residual1 => (⟨20334060721280000000, 0⟩, ⟨20334070794560000000, 0⟩)
  | .residual2 => (⟨58742816383704366160, 0⟩, ⟨58742845484278301320, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨5083515180320000000, 0⟩, ⟨5083517698640000000, 0⟩)

def priceD7Chunk059_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk068 compactSamplesD7Chunk068_checked ⟨0, by decide⟩]

theorem priceD7Chunk059_ledger : (compactLinkedCheck geometryD7Chunk059 priceD7Chunk059_scores priceD7Chunk059 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk059) 9330821018910720000000000000000 286037574354000) = true := by decide +kernel

theorem priceD7Chunk059_checked : compactChargeCheck geometryD7Chunk059 priceD7Chunk059 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk059_ledger).1

theorem priceD7Chunk059_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk059) 9330821018910720000000000000000 286037574354000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk059_ledger).2

end Goldbach.DS6.Finite
