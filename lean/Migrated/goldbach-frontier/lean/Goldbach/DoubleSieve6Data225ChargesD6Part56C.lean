import Goldbach.DoubleSieve6Data225GeometryD6Part56C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part117

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk280 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 4765194925179533200000000⟩, ⟨0, 4765193936179440200000000⟩)
  | .score2 => (⟨0, 1058931623182738744723720⟩, ⟨0, 1058931403405061178068420⟩)
  | .score3 => (⟨1429558037898013974616794, 0⟩, ⟨1429558334598012204614004, 0⟩)
  | .score4 => (⟨1413674169298607684803732, 0⟩, ⟨1413674462701962014803112, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1058931403405061178068420, 0⟩, ⟨1058931623182738744723720, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨476519393617944020000000, 0⟩, ⟨476519492517953320000000, 0⟩)

def priceD6Chunk280_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk234 compactSamplesD6Chunk234_checked ⟨1, by decide⟩]

theorem priceD6Chunk280_ledger : (compactLinkedCheck geometryD6Chunk280 priceD6Chunk280_scores priceD6Chunk280 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk280) 146932807680000000000000 7205543993250) = true := by decide +kernel

theorem priceD6Chunk280_checked : compactChargeCheck geometryD6Chunk280 priceD6Chunk280 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk280_ledger).1

theorem priceD6Chunk280_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk280) 146932807680000000000000 7205543993250 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk280_ledger).2

end Goldbach.DS6.Finite
