import Goldbach.DoubleSieve6Data225GeometryD7Part14
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part38

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk066 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 186239554942430000000⟩, ⟨0, 186239511475130000000⟩)
  | .score2 => (⟨0, 472293662548126406790⟩, ⟨0, 472293552317352259890⟩)
  | .score3 => (⟨175284246094240000000, 0⟩, ⟨175284287004640000000, 0⟩)
  | .score4 => (⟨1124740359269048023474, 0⟩, ⟨1124740621777396715014, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨472293552317352259890, 0⟩, ⟨472293662548126406790, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨21910530761780000000, 0⟩, ⟨21910535875580000000, 0⟩)

def priceD7Chunk066_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk076 compactSamplesD7Chunk076_checked ⟨0, by decide⟩]

theorem priceD7Chunk066_ledger : (compactLinkedCheck geometryD7Chunk066 priceD7Chunk066_scores priceD7Chunk066 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk066) 9330821018910720000000000000000 1228939585051500) = true := by decide +kernel

theorem priceD7Chunk066_checked : compactChargeCheck geometryD7Chunk066 priceD7Chunk066 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk066_ledger).1

theorem priceD7Chunk066_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk066) 9330821018910720000000000000000 1228939585051500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk066_ledger).2

end Goldbach.DS6.Finite
