import Goldbach.DoubleSieve6Data225GeometryD6Part17C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part35
import Goldbach.DoubleSieve6Data225SamplesD6Part36

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk083 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 89547699402154420000000⟩, ⟨0, 89547687947391660000000⟩)
  | .score2 => (⟨0, 76755150448086782364704⟩, ⟨0, 76755140629721320596192⟩)
  | .score3 => (⟨44773843973695830000000, 0⟩, ⟨44773849701077210000000, 0⟩)
  | .score4 => (⟨82440694757361002096484, 0⟩, ⟨82440705303011279186108, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨76755140629721320596192, 0⟩, ⟨76755150448086782364704, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨12792526849627380000000, 0⟩, ⟨12792528486022060000000, 0⟩)

def priceD6Chunk083_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk070 compactSamplesD6Chunk070_checked ⟨0, by decide⟩]

theorem priceD6Chunk083_ledger : (compactLinkedCheck geometryD6Chunk083 priceD6Chunk083_scores priceD6Chunk083 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk083) 146932807680000000000000 185412628800) = true := by decide +kernel

theorem priceD6Chunk083_checked : compactChargeCheck geometryD6Chunk083 priceD6Chunk083 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk083_ledger).1

theorem priceD6Chunk083_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk083) 146932807680000000000000 185412628800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk083_ledger).2

def priceD6Chunk084 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 96439894543471920000000⟩, ⟨0, 96439879128626460000000⟩)
  | .score2 => (⟨0, 82662744708142892920704⟩, ⟨0, 82662731495421736313952⟩)
  | .score3 => (⟨48219939564313230000000, 0⟩, ⟨48219947271735960000000, 0⟩)
  | .score4 => (⟨88785884034781133630004, 0⟩, ⟨88785898226220336910608, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨82662731495421736313952, 0⟩, ⟨82662744708142892920704, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨13777125589803780000000, 0⟩, ⟨13777127791924560000000, 0⟩)

def priceD6Chunk084_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk070 compactSamplesD6Chunk070_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk071 compactSamplesD6Chunk071_checked ⟨0, by decide⟩]

theorem priceD6Chunk084_ledger : (compactLinkedCheck geometryD6Chunk084 priceD6Chunk084_scores priceD6Chunk084 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk084) 146932807680000000000000 199770883200) = true := by decide +kernel

theorem priceD6Chunk084_checked : compactChargeCheck geometryD6Chunk084 priceD6Chunk084 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk084_ledger).1

theorem priceD6Chunk084_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk084) 146932807680000000000000 199770883200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk084_ledger).2

def priceD6Chunk085 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 188174839866321700000000⟩, ⟨0, 188174784892607660000000⟩)
  | .score2 => (⟨0, 161292676874026630555040⟩, ⟨0, 161292629753712875975392⟩)
  | .score3 => (⟨94087392446303830000000, 0⟩, ⟨94087419933160850000000, 0⟩)
  | .score4 => (⟨173240207066847045014884, 0⟩, ⟨173240257677547139389580, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨161292629753712875975392, 0⟩, ⟨161292676874026630555040, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨26882112127515380000000, 0⟩, ⟨26882119980903100000000, 0⟩)

def priceD6Chunk085_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk071 compactSamplesD6Chunk071_checked ⟨1, by decide⟩]

theorem priceD6Chunk085_ledger : (compactLinkedCheck geometryD6Chunk085 priceD6Chunk085_scores priceD6Chunk085 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk085) 146932807680000000000000 389539886400) = true := by decide +kernel

theorem priceD6Chunk085_checked : compactChargeCheck geometryD6Chunk085 priceD6Chunk085 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk085_ledger).1

theorem priceD6Chunk085_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk085) 146932807680000000000000 389539886400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk085_ledger).2

end Goldbach.DS6.Finite
