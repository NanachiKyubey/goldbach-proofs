import Goldbach.DoubleSieve6Data225GeometryD4Part02
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6Data225SamplesD4Part06

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD4Chunk006 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 89739148611293606099903520⟩, ⟨0, 89739120471383506923866070⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨105807550922053770000625016, 0⟩, ⟨105807579763841789177153106, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨89739120471383506923866070, 0⟩, ⟨89739148611293606099903520, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨188067269344011593705360, 0⟩, ⟨188067347450185455221860, 0⟩)
  | .rough => (⟨5680865142494502596720000000, 0⟩, ⟨5680916313978159676820000000, 0⟩)

def priceD4Chunk006_scores : List (CompactVerifiedSample 4) := [
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk022 compactSamplesD4Chunk022_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk022 compactSamplesD4Chunk022_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk022 compactSamplesD4Chunk022_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk023 compactSamplesD4Chunk023_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk023 compactSamplesD4Chunk023_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk023 compactSamplesD4Chunk023_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk023 compactSamplesD4Chunk023_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk024 compactSamplesD4Chunk024_checked ⟨0, by decide⟩]

theorem priceD4Chunk006_ledger : compactLinkedCheck geometryD4Chunk006 priceD4Chunk006_scores priceD4Chunk006 = true := by decide +kernel

theorem priceD4Chunk006_checked : compactChargeCheck geometryD4Chunk006 priceD4Chunk006 = true :=
  compactLinkedCheck_sound priceD4Chunk006_ledger

end Goldbach.DS6.Finite
