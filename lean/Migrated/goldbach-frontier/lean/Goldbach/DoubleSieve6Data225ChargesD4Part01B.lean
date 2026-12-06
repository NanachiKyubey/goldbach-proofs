import Goldbach.DoubleSieve6Data225GeometryD4Part01B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6Data225SamplesD4Part04
import Goldbach.DoubleSieve6Data225SamplesD4Part05
import Goldbach.DoubleSieve6Data225SamplesD4Part06

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD4Chunk004 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨884248652593301813025797010, 0⟩, ⟨884248966971250623511121944, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨713643783894324972544245190, 0⟩, ⟨713644203304022322492528904, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨160524932027854600614, 0⟩, ⟨160524981940510207558, 0⟩)
  | .rough => (⟨6698683957291121981620000000, 0⟩, ⟨6698730395265116385740000000, 0⟩)

def priceD4Chunk004_scores : List (CompactVerifiedSample 4) := [
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk013 compactSamplesD4Chunk013_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk013 compactSamplesD4Chunk013_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk013 compactSamplesD4Chunk013_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk014 compactSamplesD4Chunk014_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk014 compactSamplesD4Chunk014_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk014 compactSamplesD4Chunk014_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk014 compactSamplesD4Chunk014_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk015 compactSamplesD4Chunk015_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk015 compactSamplesD4Chunk015_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk015 compactSamplesD4Chunk015_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk015 compactSamplesD4Chunk015_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk016 compactSamplesD4Chunk016_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk016 compactSamplesD4Chunk016_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk016 compactSamplesD4Chunk016_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk016 compactSamplesD4Chunk016_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk017 compactSamplesD4Chunk017_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk017 compactSamplesD4Chunk017_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk017 compactSamplesD4Chunk017_checked ⟨2, by decide⟩]

theorem priceD4Chunk004_ledger : compactLinkedCheck geometryD4Chunk004 priceD4Chunk004_scores priceD4Chunk004 = true := by decide +kernel

theorem priceD4Chunk004_checked : compactChargeCheck geometryD4Chunk004 priceD4Chunk004 = true :=
  compactLinkedCheck_sound priceD4Chunk004_ledger

def priceD4Chunk005 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨1008165288863497019217241658, 0⟩, ⟨1008166346089450693304160362, 0⟩)
  | .score3 => (⟨56289997382563779880000000, 0⟩, ⟨56290014802921952160000000, 0⟩)
  | .score4 => (⟨2148377787744553283240023784, 0⟩, ⟨2148380531001126314640915936, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨104737480354535607624742728, 0⟩, ⟨104737710824697579694535818, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨14897555168592391206900000000, 0⟩, ⟨14897576555712202869660000000, 0⟩)

def priceD4Chunk005_scores : List (CompactVerifiedSample 4) := [
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk017 compactSamplesD4Chunk017_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk018 compactSamplesD4Chunk018_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk018 compactSamplesD4Chunk018_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk018 compactSamplesD4Chunk018_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk018 compactSamplesD4Chunk018_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk019 compactSamplesD4Chunk019_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk019 compactSamplesD4Chunk019_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk019 compactSamplesD4Chunk019_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk019 compactSamplesD4Chunk019_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk020 compactSamplesD4Chunk020_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk020 compactSamplesD4Chunk020_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk020 compactSamplesD4Chunk020_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk020 compactSamplesD4Chunk020_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk021 compactSamplesD4Chunk021_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk021 compactSamplesD4Chunk021_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk021 compactSamplesD4Chunk021_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk021 compactSamplesD4Chunk021_checked ⟨3, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD4Chunk022 compactSamplesD4Chunk022_checked ⟨0, by decide⟩]

theorem priceD4Chunk005_ledger : compactLinkedCheck geometryD4Chunk005 priceD4Chunk005_scores priceD4Chunk005 = true := by decide +kernel

theorem priceD4Chunk005_checked : compactChargeCheck geometryD4Chunk005 priceD4Chunk005 = true :=
  compactLinkedCheck_sound priceD4Chunk005_ledger

end Goldbach.DS6.Finite
