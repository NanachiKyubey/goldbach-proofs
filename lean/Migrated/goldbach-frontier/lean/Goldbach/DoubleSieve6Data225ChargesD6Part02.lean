import Goldbach.DoubleSieve6Data225GeometryD6Part02
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part03
import Goldbach.DoubleSieve6Data225SamplesD6Part04
import Goldbach.DoubleSieve6Data225SamplesD6Part05
import Goldbach.DoubleSieve6Data225SamplesD6Part06

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk006 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 18299586404764980000000⟩, ⟨0, 18299577784915170000000⟩)
  | .score2 => (⟨0, 30511260644410173841056⟩, ⟨0, 30511246259326812316352⟩)
  | .score3 => (⟨41254760230682160000000, 0⟩, ⟨41254779751369200000000, 0⟩)
  | .score4 => (⟨31367093528437773911666, 0⟩, ⟨31367108264507825217156, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨30511246259326812316352, 0⟩, ⟨30511260644410173841056, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨6262154181663588, 0⟩, ⟨6262157165121540, 0⟩)
  | .rough => (⟨4066572841092260000000, 0⟩, ⟨4066574756614440000000, 0⟩)

def priceD6Chunk006_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk006 compactSamplesD6Chunk006_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk006 compactSamplesD6Chunk006_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk007 compactSamplesD6Chunk007_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk007 compactSamplesD6Chunk007_checked ⟨1, by decide⟩]

theorem priceD6Chunk006_ledger : (compactLinkedCheck geometryD6Chunk006 priceD6Chunk006_scores priceD6Chunk006 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk006) 146932807680000000000000 56840313600) = true := by decide +kernel

theorem priceD6Chunk006_checked : compactChargeCheck geometryD6Chunk006 priceD6Chunk006 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk006_ledger).1

theorem priceD6Chunk006_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk006) 146932807680000000000000 56840313600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk006_ledger).2

def priceD6Chunk007 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 27889600548289350000000⟩, ⟨0, 27889584056499120000000⟩)
  | .score2 => (⟨0, 34305159694965307829296⟩, ⟨0, 34305139291894979188244⟩)
  | .score3 => (⟨39201459095969700000000, 0⟩, ⟨39201482727084420000000, 0⟩)
  | .score4 => (⟨35157031695343990473944, 0⟩, ⟨35157052420108198799194, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨34305139291894979188244, 0⟩, ⟨34305159694965307829296, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨6786857519358912, 0⟩, ⟨6786861802953624, 0⟩)
  | .rough => (⟨4568575029491060000000, 0⟩, ⟨4568577740542500000000, 0⟩)

def priceD6Chunk007_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk008 compactSamplesD6Chunk008_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk008 compactSamplesD6Chunk008_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk009 compactSamplesD6Chunk009_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk009 compactSamplesD6Chunk009_checked ⟨1, by decide⟩]

theorem priceD6Chunk007_ledger : (compactLinkedCheck geometryD6Chunk007 priceD6Chunk007_scores priceD6Chunk007 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk007) 146932807680000000000000 64100937600) = true := by decide +kernel

theorem priceD6Chunk007_checked : compactChargeCheck geometryD6Chunk007 priceD6Chunk007 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk007_ledger).1

theorem priceD6Chunk007_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk007) 146932807680000000000000 64100937600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk007_ledger).2

def priceD6Chunk008 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 68095540550953470000000⟩, ⟨0, 68095489675209060000000⟩)
  | .score2 => (⟨0, 62476838280532466007052⟩, ⟨0, 62476791242064426647100⟩)
  | .score3 => (⟨55939345286983440000000, 0⟩, ⟨55939387796454630000000, 0⟩)
  | .score4 => (⟨62476776357884231184000, 0⟩, ⟨62476823396341064318080, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨62476791242064426647100, 0⟩, ⟨62476838280532466007052, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨14884180195463100, 0⟩, ⟨14884191401688972, 0⟩)
  | .rough => (⟨8268988997479500000000, 0⟩, ⟨8268995223160540000000, 0⟩)

def priceD6Chunk008_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk010 compactSamplesD6Chunk010_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk010 compactSamplesD6Chunk010_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk011 compactSamplesD6Chunk011_checked ⟨0, by decide⟩]

theorem priceD6Chunk008_ledger : (compactLinkedCheck geometryD6Chunk008 priceD6Chunk008_scores priceD6Chunk008 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk008) 146932807680000000000000 117310939200) = true := by decide +kernel

theorem priceD6Chunk008_checked : compactChargeCheck geometryD6Chunk008 priceD6Chunk008 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk008_ledger).1

theorem priceD6Chunk008_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk008) 146932807680000000000000 117310939200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk008_ledger).2

end Goldbach.DS6.Finite
