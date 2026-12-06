import Goldbach.DoubleSieve6Data225GeometryD5Part02B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD5Part05
import Goldbach.DoubleSieve6Data225SamplesD5Part06

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD5Chunk009 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨17440485464940552380000000, 0⟩, ⟨17440491573754592900000000, 0⟩)
  | .score2 => (⟨3152132979543474577240554, 0⟩, ⟨3152134147446843667573902, 0⟩)
  | .score3 => (⟨7697093523653888900000000, 0⟩, ⟨7697095394958805320000000, 0⟩)
  | .score4 => (⟨13887499198865677329871424, 0⟩, ⟨13887503557344886960292264, 0⟩)
  | .residual1 => (⟨18878764101754127820000000, 0⟩, ⟨18878768890547900930000000, 0⟩)
  | .residual2 => (⟨255869872560841450703896, 0⟩, ⟨255870103492893683187068, 0⟩)
  | .residual3 => (⟨11494106092812378690000000, 0⟩, ⟨11494109254187796810000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨8882370465927256180000000, 0⟩, ⟨8882373625329861380000000, 0⟩)

def priceD5Chunk009_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk017 compactSamplesD5Chunk017_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk017 compactSamplesD5Chunk017_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk017 compactSamplesD5Chunk017_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk018 compactSamplesD5Chunk018_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk018 compactSamplesD5Chunk018_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk018 compactSamplesD5Chunk018_checked ⟨2, by decide⟩]

theorem priceD5Chunk009_ledger : (compactLinkedCheck geometryD5Chunk009 priceD5Chunk009_scores priceD5Chunk009 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk009) 18139852800000000 183117312) = true := by decide +kernel

theorem priceD5Chunk009_checked : compactChargeCheck geometryD5Chunk009 priceD5Chunk009 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk009_ledger).1

theorem priceD5Chunk009_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk009) 18139852800000000 183117312 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk009_ledger).2

def priceD5Chunk010 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨41551451933841980650000000, 0⟩, ⟨41551459875123337330000000, 0⟩)
  | .score2 => (⟨0, 12111078375147846121639504⟩, ⟨0, 12111076341222605700291316⟩)
  | .score3 => (⟨34705775841627471020000000, 0⟩, ⟨34705781075498576140000000, 0⟩)
  | .score4 => (⟨52321451627167953702655512, 0⟩, ⟨52321460801140715033887220, 0⟩)
  | .residual1 => (⟨41559252442647104400000000, 0⟩, ⟨41559260383286344380000000, 0⟩)
  | .residual2 => (⟨12352332116517207848279144, 0⟩, ⟨12352333773589423491063492, 0⟩)
  | .residual3 => (⟨8973168251899250980000000, 0⟩, ⟨8973171040532823160000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨23133975471519371700000000, 0⟩, ⟨23133979765145304540000000, 0⟩)

def priceD5Chunk010_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk019 compactSamplesD5Chunk019_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk019 compactSamplesD5Chunk019_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk019 compactSamplesD5Chunk019_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk020 compactSamplesD5Chunk020_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk020 compactSamplesD5Chunk020_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk020 compactSamplesD5Chunk020_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk021 compactSamplesD5Chunk021_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk021 compactSamplesD5Chunk021_checked ⟨1, by decide⟩]

theorem priceD5Chunk010_ledger : (compactLinkedCheck geometryD5Chunk010 priceD5Chunk010_scores priceD5Chunk010 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk010) 18139852800000000 388415910) = true := by decide +kernel

theorem priceD5Chunk010_checked : compactChargeCheck geometryD5Chunk010 priceD5Chunk010 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk010_ledger).1

theorem priceD5Chunk010_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk010) 18139852800000000 388415910 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk010_ledger).2

end Goldbach.DS6.Finite
