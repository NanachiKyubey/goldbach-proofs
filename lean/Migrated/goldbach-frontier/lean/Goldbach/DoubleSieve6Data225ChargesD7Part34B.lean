import Goldbach.DoubleSieve6Data225GeometryD7Part34B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part93

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk167 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 198451829326040000000⟩, ⟨0, 198451617983090000000⟩)
  | .score2 => (⟨0, 3616231504218747326520⟩, ⟨0, 3616227653082496378170⟩)
  | .score3 => (⟨3373677505712530000000, 0⟩, ⟨3373681098542680000000, 0⟩)
  | .score4 => (⟨17599190096791945342834, 0⟩, ⟨17599208839217885068504, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3616227653082496378170, 0⟩, ⟨3616231504218747326520, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨396903235966180000000, 0⟩, ⟨396903658652080000000, 0⟩)

def priceD7Chunk167_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk186 compactSamplesD7Chunk186_checked ⟨0, by decide⟩]

theorem priceD7Chunk167_ledger : (compactLinkedCheck geometryD7Chunk167 priceD7Chunk167_scores priceD7Chunk167 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk167) 9330821018910720000000000000000 22133985209567280) = true := by decide +kernel

theorem priceD7Chunk167_checked : compactChargeCheck geometryD7Chunk167 priceD7Chunk167 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk167_ledger).1

theorem priceD7Chunk167_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk167) 9330821018910720000000000000000 22133985209567280 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk167_ledger).2

end Goldbach.DS6.Finite
