import Goldbach.DoubleSieve6Data225GeometryD7Part25
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part69

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk121 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 22267819437680000000⟩, ⟨0, 22267810832240000000⟩)
  | .score2 => (⟨0, 84122847761388148230⟩, ⟨0, 84122815251958068390⟩)
  | .score3 => (⟨44535621664480000000, 0⟩, ⟨44535638875360000000, 0⟩)
  | .score4 => (⟨242703627984476074034, 0⟩, ⟨242703721777778169938, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨84122815251958068390, 0⟩, ⟨84122847761388148230, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨5566952708060000000, 0⟩, ⟨5566954859420000000, 0⟩)

def priceD7Chunk121_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk138 compactSamplesD7Chunk138_checked ⟨0, by decide⟩]

theorem priceD7Chunk121_ledger : (compactLinkedCheck geometryD7Chunk121 priceD7Chunk121_scores priceD7Chunk121 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk121) 9330821018910720000000000000000 312096796237800) = true := by decide +kernel

theorem priceD7Chunk121_checked : compactChargeCheck geometryD7Chunk121 priceD7Chunk121 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk121_ledger).1

theorem priceD7Chunk121_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk121) 9330821018910720000000000000000 312096796237800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk121_ledger).2

end Goldbach.DS6.Finite
