import Goldbach.DoubleSieve6Data225GeometryD5Part01
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD5Part01
import Goldbach.DoubleSieve6Data225SamplesD5Part02

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD5Chunk001 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨13925047866955170640000000, 0⟩, ⟨13925053195646693820000000, 0⟩)
  | .score2 => (⟨1288977693393841570180732, 0⟩, ⟨1288978174651335575048466, 0⟩)
  | .score3 => (⟨13925047866955170640000000, 0⟩, ⟨13925053195646693820000000, 0⟩)
  | .score4 => (⟨6831567187003832612859280, 0⟩, ⟨6831569737663104215003640, 0⟩)
  | .residual1 => (⟨13925047866955170640000000, 0⟩, ⟨13925053195646693820000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨2900195532347733320000000, 0⟩, ⟨2900196615175497660000000, 0⟩)

def priceD5Chunk001_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk001 compactSamplesD5Chunk001_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk001 compactSamplesD5Chunk001_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk001 compactSamplesD5Chunk001_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk002 compactSamplesD5Chunk002_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk002 compactSamplesD5Chunk002_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk002 compactSamplesD5Chunk002_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk003 compactSamplesD5Chunk003_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk003 compactSamplesD5Chunk003_checked ⟨1, by decide⟩]

theorem priceD5Chunk001_ledger : (compactLinkedCheck geometryD5Chunk001 priceD5Chunk001_scores priceD5Chunk001 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk001) 18139852800000000 53090883) = true := by decide +kernel

theorem priceD5Chunk001_checked : compactChargeCheck geometryD5Chunk001 priceD5Chunk001 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk001_ledger).1

theorem priceD5Chunk001_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk001) 18139852800000000 53090883 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk001_ledger).2

def priceD5Chunk002 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨21905195456686237040000000, 0⟩, ⟨21905207701249185260000000, 0⟩)
  | .score2 => (⟨0, 7458022713143074988628270⟩, ⟨0, 7458016708381359504629256⟩)
  | .score3 => (⟨28223465000638058550000000, 0⟩, ⟨28223482561316446860000000, 0⟩)
  | .score4 => (⟨27856322091804556230644164, 0⟩, ⟨27856341853377366798317140, 0⟩)
  | .residual1 => (⟨21905195456686237040000000, 0⟩, ⟨21905207701249185260000000, 0⟩)
  | .residual2 => (⟨7458016708381359504629256, 0⟩, ⟨7458022713143074988628270, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨8288011556833406720000000, 0⟩, ⟨8288017313809840100000000, 0⟩)

def priceD5Chunk002_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk003 compactSamplesD5Chunk003_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk004 compactSamplesD5Chunk004_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk004 compactSamplesD5Chunk004_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk004 compactSamplesD5Chunk004_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk005 compactSamplesD5Chunk005_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk005 compactSamplesD5Chunk005_checked ⟨1, by decide⟩]

theorem priceD5Chunk002_ledger : (compactLinkedCheck geometryD5Chunk002 priceD5Chunk002_scores priceD5Chunk002 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk002) 18139852800000000 140503689) = true := by decide +kernel

theorem priceD5Chunk002_checked : compactChargeCheck geometryD5Chunk002 priceD5Chunk002 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk002_ledger).1

theorem priceD5Chunk002_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk002) 18139852800000000 140503689 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk002_ledger).2

def priceD5Chunk003 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 4964196204176648320000000⟩, ⟨0, 4964192394209908730000000⟩)
  | .score2 => (⟨0, 11637168814018865392760026⟩, ⟨0, 11637154538038148821395488⟩)
  | .score3 => (⟨16274382092453828160000000, 0⟩, ⟨16274398994034455470000000, 0⟩)
  | .score4 => (⟨80030160529337637673823042, 0⟩, ⟨80030205151725207481608342, 0⟩)
  | .residual1 => (⟨1179184697211898000000000, 0⟩, ⟨1179185131169995310000000, 0⟩)
  | .residual2 => (⟨14436269496630040601934738, 0⟩, ⟨14436280908452735671770124, 0⟩)
  | .residual3 => (⟨333889240224226060000000, 0⟩, ⟨333889375354139810000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨24725582277158628320000000, 0⟩, ⟨24725598390761377180000000, 0⟩)

def priceD5Chunk003_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk005 compactSamplesD5Chunk005_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk006 compactSamplesD5Chunk006_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk006 compactSamplesD5Chunk006_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk006 compactSamplesD5Chunk006_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk007 compactSamplesD5Chunk007_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk007 compactSamplesD5Chunk007_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk007 compactSamplesD5Chunk007_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk008 compactSamplesD5Chunk008_checked ⟨0, by decide⟩]

theorem priceD5Chunk003_ledger : (compactLinkedCheck geometryD5Chunk003 priceD5Chunk003_scores priceD5Chunk003 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk003) 18139852800000000 421250232) = true := by decide +kernel

theorem priceD5Chunk003_checked : compactChargeCheck geometryD5Chunk003 priceD5Chunk003 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk003_ledger).1

theorem priceD5Chunk003_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk003) 18139852800000000 421250232 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk003_ledger).2

end Goldbach.DS6.Finite
