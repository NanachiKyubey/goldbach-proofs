import Goldbach.DoubleSieve6Data225GeometryD7Part17B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part46

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk082 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1600144940890000000⟩, ⟨0, 1600144927850000000⟩)
  | .score2 => (⟨0, 43381691107107819890⟩, ⟨0, 43381690753579062850⟩)
  | .score3 => (⟨44804057979800000000, 0⟩, ⟨44804058344920000000, 0⟩)
  | .score4 => (⟨167126215625843793970, 0⟩, ⟨167126216987799085538, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨43381690753579062850, 0⟩, ⟨43381691107107819890, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3200289855700000000, 0⟩, ⟨3200289881780000000, 0⟩)

def priceD7Chunk082_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk092 compactSamplesD7Chunk092_checked ⟨0, by decide⟩]

theorem priceD7Chunk082_ledger : (compactLinkedCheck geometryD7Chunk082 priceD7Chunk082_scores priceD7Chunk082 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk082) 9330821018910720000000000000000 179308370304000) = true := by decide +kernel

theorem priceD7Chunk082_checked : compactChargeCheck geometryD7Chunk082 priceD7Chunk082 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk082_ledger).1

theorem priceD7Chunk082_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk082) 9330821018910720000000000000000 179308370304000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk082_ledger).2

end Goldbach.DS6.Finite
