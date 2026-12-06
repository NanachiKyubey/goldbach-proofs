import Goldbach.DoubleSieve6Data225GeometryD6Part45B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part97

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk225 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 684456531193635690000000⟩, ⟨0, 684456344208547330000000⟩)
  | .score2 => (⟨0, 309588460335119978913288⟩, ⟨0, 309588371074184028173284⟩)
  | .score3 => (⟨333148813333544984232828, 0⟩, ⟨333148923512391558711360, 0⟩)
  | .score4 => (⟨335255705209810093877874, 0⟩, ⟨335255799968762884555920, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨309588371074184028173284, 0⟩, ⟨309588460335119978913288, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨93885763828835860000000, 0⟩, ⟨93885789956443200000000, 0⟩)

def priceD6Chunk225_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk193 compactSamplesD6Chunk193_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk193 compactSamplesD6Chunk193_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk194 compactSamplesD6Chunk194_checked ⟨0, by decide⟩]

theorem priceD6Chunk225_ledger : (compactLinkedCheck geometryD6Chunk225 priceD6Chunk225_scores priceD6Chunk225 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk225) 146932807680000000000000 1331981547300) = true := by decide +kernel

theorem priceD6Chunk225_checked : compactChargeCheck geometryD6Chunk225 priceD6Chunk225 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk225_ledger).1

theorem priceD6Chunk225_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk225) 146932807680000000000000 1331981547300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk225_ledger).2

end Goldbach.DS6.Finite
