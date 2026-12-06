import Goldbach.DoubleSieve6Data225GeometryD5Part02
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD5Part04

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD5Chunk006 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 153361303874220904100000000⟩, ⟨0, 153361200681062575380000000⟩)
  | .score2 => (⟨0, 41645243521687271089708614⟩, ⟨0, 41645219903767498927447876⟩)
  | .score3 => (⟨51063719004490959510000000, 0⟩, ⟨51063736123510642950000000, 0⟩)
  | .score4 => (⟨99821098976317602491039180, 0⟩, ⟨99821153077852649008749900, 0⟩)
  | .residual1 => (⟨4228270153508838980000000, 0⟩, ⟨4228274316062996420000000, 0⟩)
  | .residual2 => (⟨41645221595077225352646444, 0⟩, ⟨41645245212995332493244206, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨122454839095874090100000000, 0⟩, ⟨122454904939085703200000000, 0⟩)

def priceD5Chunk006_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk013 compactSamplesD5Chunk013_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk013 compactSamplesD5Chunk013_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk014 compactSamplesD5Chunk014_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk014 compactSamplesD5Chunk014_checked ⟨1, by decide⟩]

theorem priceD5Chunk006_ledger : (compactLinkedCheck geometryD5Chunk006 priceD5Chunk006_scores priceD5Chunk006 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk006) 18139852800000000 2537701620) = true := by decide +kernel

theorem priceD5Chunk006_checked : compactChargeCheck geometryD5Chunk006 priceD5Chunk006 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk006_ledger).1

theorem priceD5Chunk006_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk006) 18139852800000000 2537701620 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk006_ledger).2

def priceD5Chunk007 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨11949672003643310230000000, 0⟩, ⟨11949689094763016320000000, 0⟩)
  | .score2 => (⟨0, 184592126402361198838708⟩, ⟨0, 184588340667410878292944⟩)
  | .score3 => (⟨22846873150486614500000000, 0⟩, ⟨22846892356344847570000000, 0⟩)
  | .score4 => (⟨41637841089844633738524596, 0⟩, ⟨41637885444198460046940260, 0⟩)
  | .residual1 => (⟨17012073435368119130000000, 0⟩, ⟨17012085359903808150000000, 0⟩)
  | .residual2 => (⟨2249950633184981055934154, 0⟩, ⟨2249952929441214621789820, 0⟩)
  | .residual3 => (⟨4647034498486784720000000, 0⟩, ⟨4647037849784373270000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨34954768390571345320000000, 0⟩, ⟨34954805385100495800000000, 0⟩)

def priceD5Chunk007_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk014 compactSamplesD5Chunk014_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk015 compactSamplesD5Chunk015_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk015 compactSamplesD5Chunk015_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk015 compactSamplesD5Chunk015_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk016 compactSamplesD5Chunk016_checked ⟨0, by decide⟩]

theorem priceD5Chunk007_ledger : (compactLinkedCheck geometryD5Chunk007 priceD5Chunk007_scores priceD5Chunk007 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk007) 18139852800000000 725502600) = true := by decide +kernel

theorem priceD5Chunk007_checked : compactChargeCheck geometryD5Chunk007 priceD5Chunk007 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk007_ledger).1

theorem priceD5Chunk007_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk007) 18139852800000000 725502600 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk007_ledger).2

def priceD5Chunk008 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨170532247378075553300000000, 0⟩, ⟨170532358351935812040000000, 0⟩)
  | .score2 => (⟨31859411513565532464876180, 0⟩, ⟨31859433449224872559949040, 0⟩)
  | .score3 => (⟨40747792463010706350000000, 0⟩, ⟨40747810858435851120000000, 0⟩)
  | .score4 => (⟨196251899346466145148089700, 0⟩, ⟨196252045345119384618536664, 0⟩)
  | .residual1 => (⟨170532247378075553300000000, 0⟩, ⟨170532358351935812040000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨129784454915064846950000000, 0⟩, ⟨129784547493499960920000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨116201857427394611500000000, 0⟩, ⟨116201943874021343880000000, 0⟩)

def priceD5Chunk008_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk016 compactSamplesD5Chunk016_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk016 compactSamplesD5Chunk016_checked ⟨2, by decide⟩]

theorem priceD5Chunk008_ledger : (compactLinkedCheck geometryD5Chunk008 priceD5Chunk008_scores priceD5Chunk008 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk008) 18139852800000000 2192560686) = true := by decide +kernel

theorem priceD5Chunk008_checked : compactChargeCheck geometryD5Chunk008 priceD5Chunk008 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk008_ledger).1

theorem priceD5Chunk008_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk008) 18139852800000000 2192560686 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk008_ledger).2

end Goldbach.DS6.Finite
