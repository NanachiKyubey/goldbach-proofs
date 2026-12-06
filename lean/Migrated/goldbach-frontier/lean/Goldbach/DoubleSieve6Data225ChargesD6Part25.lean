import Goldbach.DoubleSieve6Data225GeometryD6Part25
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part54
import Goldbach.DoubleSieve6Data225SamplesD6Part55

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk121 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 57550183669082760000000⟩, ⟨0, 57550174254531570000000⟩)
  | .score2 => (⟨0, 187570915708321894553000⟩, ⟨0, 187570885023867473952250⟩)
  | .score3 => (⟨307275490492586280000000, 0⟩, ⟨307275540007643340000000, 0⟩)
  | .score4 => (⟨306979618811417119342154, 0⟩, ⟨306979668918413058803712, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨187570885023867473952250, 0⟩, ⟨187570915708321894553000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨38366782836354380000000, 0⟩, ⟨38366789112721840000000, 0⟩)

def priceD6Chunk121_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk107 compactSamplesD6Chunk107_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk108 compactSamplesD6Chunk108_checked ⟨0, by decide⟩]

theorem priceD6Chunk121_ledger : (compactLinkedCheck geometryD6Chunk121 priceD6Chunk121_scores priceD6Chunk121 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk121) 146932807680000000000000 515440041480) = true := by decide +kernel

theorem priceD6Chunk121_checked : compactChargeCheck geometryD6Chunk121 priceD6Chunk121 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk121_ledger).1

theorem priceD6Chunk121_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk121) 146932807680000000000000 515440041480 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk121_ledger).2

def priceD6Chunk122 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 286691726686415790000000⟩, ⟨0, 286691489623667730000000⟩)
  | .score2 => (⟨0, 573383185793886672678596⟩, ⟨0, 573382711668611811243452⟩)
  | .score3 => (⟨477819149372779550000000, 0⟩, ⟨477819544477359650000000, 0⟩)
  | .score4 => (⟨1635961198190611379727038, 0⟩, ⟨1635962550952975800396674, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨573382711668611811243452, 0⟩, ⟨573383185793886672678596, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨191127659749111820000000, 0⟩, ⟨191127817790943860000000, 0⟩)

def priceD6Chunk122_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk108 compactSamplesD6Chunk108_checked ⟨1, by decide⟩]

theorem priceD6Chunk122_ledger : (compactLinkedCheck geometryD6Chunk122 priceD6Chunk122_scores priceD6Chunk122 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk122) 146932807680000000000000 2381944102920) = true := by decide +kernel

theorem priceD6Chunk122_checked : compactChargeCheck geometryD6Chunk122 priceD6Chunk122 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk122_ledger).1

theorem priceD6Chunk122_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk122) 146932807680000000000000 2381944102920 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk122_ledger).2

def priceD6Chunk123 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 123625523777616720000000⟩, ⟨0, 123625425423769410000000⟩)
  | .score2 => (⟨0, 247250932171411247557728⟩, ⟨0, 247250735463808424481884⟩)
  | .score3 => (⟨123625425423769410000000, 0⟩, ⟨123625523777616720000000, 0⟩)
  | .score4 => (⟨749110976872995034570726, 0⟩, ⟨749111572850290037233392, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨247250735463808424481884, 0⟩, ⟨247250932171411247557728, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨82416950282512940000000, 0⟩, ⟨82417015851744480000000, 0⟩)

def priceD6Chunk123_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk109 compactSamplesD6Chunk109_checked ⟨0, by decide⟩]

theorem priceD6Chunk123_ledger : (compactLinkedCheck geometryD6Chunk123 priceD6Chunk123_scores priceD6Chunk123 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk123) 146932807680000000000000 1020512550960) = true := by decide +kernel

theorem priceD6Chunk123_checked : compactChargeCheck geometryD6Chunk123 priceD6Chunk123 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk123_ledger).1

theorem priceD6Chunk123_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk123) 146932807680000000000000 1020512550960 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk123_ledger).2

end Goldbach.DS6.Finite
