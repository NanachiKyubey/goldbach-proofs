import Goldbach.DoubleSieve6Data225GeometryD6Part13
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part28
import Goldbach.DoubleSieve6Data225SamplesD6Part29

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk061 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1113118259668305240000000⟩, ⟨0, 1113118102951047840000000⟩)
  | .score2 => (⟨0, 1007535453445004794564700⟩, ⟨0, 1007535312171875583646768⟩)
  | .score3 => (⟨122156671798267920000000, 0⟩, ⟨122156685088617360000000, 0⟩)
  | .score4 => (⟨1301153299113417478389760, 0⟩, ⟨1301153482883377937856408, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1007535312171875583646768, 0⟩, ⟨1007535453445004794564700, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨185519683825174640000000, 0⟩, ⟨185519709944717540000000, 0⟩)

def priceD6Chunk061_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk056 compactSamplesD6Chunk056_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk056 compactSamplesD6Chunk056_checked ⟨1, by decide⟩]

theorem priceD6Chunk061_ledger : (compactLinkedCheck geometryD6Chunk061 priceD6Chunk061_scores priceD6Chunk061 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk061) 146932807680000000000000 2582449246800) = true := by decide +kernel

theorem priceD6Chunk061_checked : compactChargeCheck geometryD6Chunk061 priceD6Chunk061 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk061_ledger).1

theorem priceD6Chunk061_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk061) 146932807680000000000000 2582449246800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk061_ledger).2

def priceD6Chunk062 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 538040805888244920000000⟩, ⟨0, 538040678873032320000000⟩)
  | .score2 => (⟨0, 518113227148320226424484⟩, ⟨0, 518113104837408160054464⟩)
  | .score3 => (⟨269020339436516160000000, 0⟩, ⟨269020402944122460000000, 0⟩)
  | .score4 => (⟨597822737396400856430080, 0⟩, ⟨597822878524358405224480, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨518113104837408160054464, 0⟩, ⟨518113227148320226424484, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨89673446478838720000000, 0⟩, ⟨89673467648040820000000, 0⟩)

def priceD6Chunk062_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk057 compactSamplesD6Chunk057_checked ⟨0, by decide⟩]

theorem priceD6Chunk062_ledger : (compactLinkedCheck geometryD6Chunk062 priceD6Chunk062_scores priceD6Chunk062 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk062) 146932807680000000000000 1274592357000) = true := by decide +kernel

theorem priceD6Chunk062_checked : compactChargeCheck geometryD6Chunk062 priceD6Chunk062 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk062_ledger).1

theorem priceD6Chunk062_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk062) 146932807680000000000000 1274592357000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk062_ledger).2

def priceD6Chunk063 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 194316525558697920000000⟩, ⟨0, 194316292817412960000000⟩)
  | .score2 => (⟨0, 187119566106622757527584⟩, ⟨0, 187119341985446590976592⟩)
  | .score3 => (⟨97158146408706480000000, 0⟩, ⟨97158262779348960000000, 0⟩)
  | .score4 => (⟨215906905656550925594240, 0⟩, ⟨215907164257875218356480, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨187119341985446590976592, 0⟩, ⟨187119566106622757527584, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨32386048802902160000000, 0⟩, ⟨32386087593116320000000, 0⟩)

def priceD6Chunk063_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk057 compactSamplesD6Chunk057_checked ⟨1, by decide⟩]

theorem priceD6Chunk063_ledger : (compactLinkedCheck geometryD6Chunk063 priceD6Chunk063_scores priceD6Chunk063 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk063) 146932807680000000000000 458029843650) = true := by decide +kernel

theorem priceD6Chunk063_checked : compactChargeCheck geometryD6Chunk063 priceD6Chunk063 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk063_ledger).1

theorem priceD6Chunk063_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk063) 146932807680000000000000 458029843650 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk063_ledger).2

def priceD6Chunk064 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1553363817348521760000000⟩, ⟨0, 1553363402929624920000000⟩)
  | .score2 => (⟨0, 1495831415636239355018352⟩, ⟨0, 1495831016566299522950484⟩)
  | .score3 => (⟨776681701464812460000000, 0⟩, ⟨776681908674260880000000, 0⟩)
  | .score4 => (⟨1725958646204737497944480, 0⟩, ⟨1725959106669994245101440, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1495831016566299522950484, 0⟩, ⟨1495831415636239355018352, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨258893900488270820000000, 0⟩, ⟨258893969558086960000000, 0⟩)

def priceD6Chunk064_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk058 compactSamplesD6Chunk058_checked ⟨0, by decide⟩]

theorem priceD6Chunk064_ledger : (compactLinkedCheck geometryD6Chunk064 priceD6Chunk064_scores priceD6Chunk064 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk064) 146932807680000000000000 3658227502500) = true := by decide +kernel

theorem priceD6Chunk064_checked : compactChargeCheck geometryD6Chunk064 priceD6Chunk064 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk064_ledger).1

theorem priceD6Chunk064_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk064) 146932807680000000000000 3658227502500 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk064_ledger).2

end Goldbach.DS6.Finite
