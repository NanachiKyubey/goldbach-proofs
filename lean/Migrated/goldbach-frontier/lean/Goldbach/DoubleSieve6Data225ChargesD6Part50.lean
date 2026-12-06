import Goldbach.DoubleSieve6Data225GeometryD6Part50
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part107
import Goldbach.DoubleSieve6Data225SamplesD6Part108

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk246 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 107369947281207920000000⟩, ⟨0, 107369934805441040000000⟩)
  | .score2 => (⟨0, 44912902001114988356384⟩, ⟨0, 44912896782495537955808⟩)
  | .score3 => (⟨44211147099418432813152, 0⟩, ⟨44211152236498619265696, 0⟩)
  | .score4 => (⟨50527019301507034846032, 0⟩, ⟨50527025172455127429936, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨44912896782495537955808, 0⟩, ⟨44912902001114988356384, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨12631757035934240000000, 0⟩, ⟨12631758503671520000000, 0⟩)

def priceD6Chunk246_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk213 compactSamplesD6Chunk213_checked ⟨1, by decide⟩]

theorem priceD6Chunk246_ledger : (compactLinkedCheck geometryD6Chunk246 priceD6Chunk246_scores priceD6Chunk246 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk246) 146932807680000000000000 187228683900) = true := by decide +kernel

theorem priceD6Chunk246_checked : compactChargeCheck geometryD6Chunk246 priceD6Chunk246 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk246_ledger).1

theorem priceD6Chunk246_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk246) 146932807680000000000000 187228683900 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk246_ledger).2

def priceD6Chunk247 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 4547986952850251130000000⟩, ⟨0, 4547985559733467430000000⟩)
  | .score2 => (⟨0, 1902425189617872044273676⟩, ⟨0, 1902424606876433058976436⟩)
  | .score3 => (⟨1872699829349414595094884, 0⟩, ⟨1872700402985704515876444, 0⟩)
  | .score4 => (⟨2140228124158115047832094, 0⟩, ⟨2140228779742369120567554, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1902424606876433058976436, 0⟩, ⟨1902425189617872044273676, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨535057124674525580000000, 0⟩, ⟨535057288570617780000000, 0⟩)

def priceD6Chunk247_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk214 compactSamplesD6Chunk214_checked ⟨0, by decide⟩]

theorem priceD6Chunk247_ledger : (compactLinkedCheck geometryD6Chunk247 priceD6Chunk247_scores priceD6Chunk247 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk247) 146932807680000000000000 7872844150800) = true := by decide +kernel

theorem priceD6Chunk247_checked : compactChargeCheck geometryD6Chunk247 priceD6Chunk247 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk247_ledger).1

theorem priceD6Chunk247_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk247) 146932807680000000000000 7872844150800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk247_ledger).2

def priceD6Chunk248 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1188811738846007030000000⟩, ⟨0, 1188811423200429270000000⟩)
  | .score2 => (⟨0, 493240917451011817325260⟩, ⟨0, 493240785890071539397308⟩)
  | .score3 => (⟨475876836096166825976652, 0⟩, ⟨475876964468924385670940, 0⟩)
  | .score4 => (⟨511112492341833474001134, 0⟩, ⟨511112627611259323355046, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨493240785890071539397308, 0⟩, ⟨493240917451011817325260, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨138724023920116740000000, 0⟩, ⟨138724060921645300000000, 0⟩)

def priceD6Chunk248_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk214 compactSamplesD6Chunk214_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk215 compactSamplesD6Chunk215_checked ⟨0, by decide⟩]

theorem priceD6Chunk248_ledger : (compactLinkedCheck geometryD6Chunk248 priceD6Chunk248_scores priceD6Chunk248 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk248) 146932807680000000000000 2043632482650) = true := by decide +kernel

theorem priceD6Chunk248_checked : compactChargeCheck geometryD6Chunk248 priceD6Chunk248 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk248_ledger).1

theorem priceD6Chunk248_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk248) 146932807680000000000000 2043632482650 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk248_ledger).2

end Goldbach.DS6.Finite
