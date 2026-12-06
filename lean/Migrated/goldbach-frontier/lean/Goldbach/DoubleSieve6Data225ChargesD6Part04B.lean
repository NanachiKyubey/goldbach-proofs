import Goldbach.DoubleSieve6Data225GeometryD6Part04B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part11
import Goldbach.DoubleSieve6Data225SamplesD6Part12

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk020 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 299805353348960077295776⟩, ⟨0, 299805094140327148728476⟩)
  | .score3 => (⟨404192303255031000000000, 0⟩, ⟨404192612106936780000000, 0⟩)
  | .score4 => (⟨727335190269485891696866, 0⟩, ⟨727335861333256353794648, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨299805094140327148728476, 0⟩, ⟨299805353348960077295776, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨62829064033116860000000, 0⟩, ⟨62829120221605480000000, 0⟩)

def priceD6Chunk020_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk022 compactSamplesD6Chunk022_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk023 compactSamplesD6Chunk023_checked ⟨0, by decide⟩]

theorem priceD6Chunk020_ledger : (compactLinkedCheck geometryD6Chunk020 priceD6Chunk020_scores priceD6Chunk020 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk020) 146932807680000000000000 793684850640) = true := by decide +kernel

theorem priceD6Chunk020_checked : compactChargeCheck geometryD6Chunk020 priceD6Chunk020 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk020_ledger).1

theorem priceD6Chunk020_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk020) 146932807680000000000000 793684850640 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk020_ledger).2

end Goldbach.DS6.Finite
