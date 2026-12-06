import Goldbach.DoubleSieve6Data225GeometryD7Part34D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part94

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk169 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 417621619367100000000⟩, ⟨0, 417621555365800000000⟩)
  | .score2 => (⟨0, 1930339151814779934156⟩, ⟨0, 1930338855986668007688⟩)
  | .score3 => (⟨1336388977170560000000, 0⟩, ⟨1336389181974720000000, 0⟩)
  | .score4 => (⟨7361407121394231362008, 0⟩, ⟨7361408249543915076996, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1930338855986668007688, 0⟩, ⟨1930339151814779934156, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨167048622146320000000, 0⟩, ⟨167048647746840000000, 0⟩)

def priceD7Chunk169_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk188 compactSamplesD7Chunk188_checked ⟨0, by decide⟩]

theorem priceD7Chunk169_ledger : (compactLinkedCheck geometryD7Chunk169 priceD7Chunk169_scores priceD7Chunk169 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk169) 9330821018910720000000000000000 9318338853357240) = true := by decide +kernel

theorem priceD7Chunk169_checked : compactChargeCheck geometryD7Chunk169 priceD7Chunk169 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk169_ledger).1

theorem priceD7Chunk169_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk169) 9330821018910720000000000000000 9318338853357240 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk169_ledger).2

end Goldbach.DS6.Finite
