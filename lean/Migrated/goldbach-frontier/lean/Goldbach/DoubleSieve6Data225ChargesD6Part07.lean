import Goldbach.DoubleSieve6Data225GeometryD6Part07
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part16
import Goldbach.DoubleSieve6Data225SamplesD6Part17
import Goldbach.DoubleSieve6Data225SamplesD6Part18

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk031 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 21738598664324790000000⟩, ⟨0, 21738594095340450000000⟩)
  | .score2 => (⟨0, 90174904282862795619116⟩, ⟨0, 90174885330043808002180⟩)
  | .score3 => (⟨150175219554479130000000, 0⟩, ⟨150175249112071470000000, 0⟩)
  | .score4 => (⟨136001171204453917355798, 0⟩, ⟨136001200531936130391922, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨90174885330043808002180, 0⟩, ⟨90174904282862795619116, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨14492396063560300000000, 0⟩, ⟨14492399109549860000000, 0⟩)

def priceD6Chunk031_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk032 compactSamplesD6Chunk032_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk033 compactSamplesD6Chunk033_checked ⟨0, by decide⟩]

theorem priceD6Chunk031_ledger : (compactLinkedCheck geometryD6Chunk031 priceD6Chunk031_scores priceD6Chunk031 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk031) 146932807680000000000000 194125377600) = true := by decide +kernel

theorem priceD6Chunk031_checked : compactChargeCheck geometryD6Chunk031 priceD6Chunk031 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk031_ledger).1

theorem priceD6Chunk031_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk031) 146932807680000000000000 194125377600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk031_ledger).2

def priceD6Chunk032 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 36822482490408780000000⟩, ⟨0, 36822476986093920000000⟩)
  | .score2 => (⟨0, 139524527146507066719176⟩, ⟨0, 139524506192289078570440⟩)
  | .score3 => (⟨238805647830555660000000, 0⟩, ⟨238805683940196840000000, 0⟩)
  | .score4 => (⟨237789249492505320131764, 0⟩, ⟨237789284872876860211660, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨139524506192289078570440, 0⟩, ⟨139524527146507066719176, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨24548317990729280000000, 0⟩, ⟨24548321660272520000000, 0⟩)

def priceD6Chunk032_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk033 compactSamplesD6Chunk033_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk034 compactSamplesD6Chunk034_checked ⟨0, by decide⟩]

theorem priceD6Chunk032_ledger : (compactLinkedCheck geometryD6Chunk032 priceD6Chunk032_scores priceD6Chunk032 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk032) 146932807680000000000000 324177336000) = true := by decide +kernel

theorem priceD6Chunk032_checked : compactChargeCheck geometryD6Chunk032 priceD6Chunk032 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk032_ledger).1

theorem priceD6Chunk032_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk032) 146932807680000000000000 324177336000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk032_ledger).2

def priceD6Chunk033 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 19555672166943750000000⟩, ⟨0, 19555667793022470000000⟩)
  | .score2 => (⟨0, 57942710907689031795000⟩, ⟨0, 57942697947927071353144⟩)
  | .score3 => (⟨41193678379913340000000, 0⟩, ⟨41193687160985580000000, 0⟩)
  | .score4 => (⟨160019759492798311622048, 0⟩, ⟨160019795443832882211168, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨57942697947927071353144, 0⟩, ⟨57942710907689031795000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨13037111862014980000000, 0⟩, ⟨13037114777962500000000, 0⟩)

def priceD6Chunk033_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk034 compactSamplesD6Chunk034_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk035 compactSamplesD6Chunk035_checked ⟨0, by decide⟩]

theorem priceD6Chunk033_ledger : (compactLinkedCheck geometryD6Chunk033 priceD6Chunk033_scores priceD6Chunk033 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk033) 146932807680000000000000 163438128000) = true := by decide +kernel

theorem priceD6Chunk033_checked : compactChargeCheck geometryD6Chunk033 priceD6Chunk033 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk033_ledger).1

theorem priceD6Chunk033_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk033) 146932807680000000000000 163438128000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk033_ledger).2

end Goldbach.DS6.Finite
