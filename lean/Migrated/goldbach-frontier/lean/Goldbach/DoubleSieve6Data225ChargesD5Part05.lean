import Goldbach.DoubleSieve6Data225GeometryD5Part05
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD5Part09
import Goldbach.DoubleSieve6Data225SamplesD5Part10
import Goldbach.DoubleSieve6Data225SamplesD5Part11

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD5Chunk021 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨27386153928181128820000000, 0⟩, ⟨27386165337751528940000000, 0⟩)
  | .score2 => (⟨15768833181136757661446750, 0⟩, ⟨15768839628076247408209258, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨12559384676327041724169914, 0⟩, ⟨12559389809832694264123228, 0⟩)
  | .residual1 => (⟨27386153928181128820000000, 0⟩, ⟨27386165337751528940000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨27386153928181128820000000, 0⟩, ⟨27386165337751528940000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨11724870351854856140000000, 0⟩, ⟨11724875096100766040000000, 0⟩)

def priceD5Chunk021_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk036 compactSamplesD5Chunk036_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk037 compactSamplesD5Chunk037_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk037 compactSamplesD5Chunk037_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk037 compactSamplesD5Chunk037_checked ⟨2, by decide⟩]

theorem priceD5Chunk021_ledger : (compactLinkedCheck geometryD5Chunk021 priceD5Chunk021_scores priceD5Chunk021 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk021) 18139852800000000 298627560) = true := by decide +kernel

theorem priceD5Chunk021_checked : compactChargeCheck geometryD5Chunk021 priceD5Chunk021 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk021_ledger).1

theorem priceD5Chunk021_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk021) 18139852800000000 298627560 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk021_ledger).2

def priceD5Chunk022 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨16791683384088750970000000, 0⟩, ⟨16791702354730181720000000, 0⟩)
  | .score2 => (⟨9672215749422823564706984, 0⟩, ⟨9672218855799939112283528, 0⟩)
  | .score3 => (⟨21836671493509671762706874, 0⟩, ⟨21836686450000924334499682, 0⟩)
  | .score4 => (⟨21521395511447706593975460, 0⟩, ⟨21521409055278351790935302, 0⟩)
  | .residual1 => (⟨29881829578212506290000000, 0⟩, ⟨29881846042582807940000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨9317288553874044235532858, 0⟩, ⟨9317292072715459897483282, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨24319382868551877780000000, 0⟩, ⟨24319397122428654280000000, 0⟩)

def priceD5Chunk022_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk038 compactSamplesD5Chunk038_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk038 compactSamplesD5Chunk038_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk038 compactSamplesD5Chunk038_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk039 compactSamplesD5Chunk039_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk039 compactSamplesD5Chunk039_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk039 compactSamplesD5Chunk039_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk040 compactSamplesD5Chunk040_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk040 compactSamplesD5Chunk040_checked ⟨1, by decide⟩]

theorem priceD5Chunk022_ledger : (compactLinkedCheck geometryD5Chunk022 priceD5Chunk022_scores priceD5Chunk022 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk022) 18139852800000000 515458728) = true := by decide +kernel

theorem priceD5Chunk022_checked : compactChargeCheck geometryD5Chunk022 priceD5Chunk022 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk022_ledger).1

theorem priceD5Chunk022_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk022) 18139852800000000 515458728 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk022_ledger).2

def priceD5Chunk023 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨22836159903917690480000000, 0⟩, ⟨22836193335529528960000000, 0⟩)
  | .score2 => (⟨1171125862649805286622408, 0⟩, ⟨1171129535395582366488506, 0⟩)
  | .score3 => (⟨66240700862041900328499076, 0⟩, ⟨66240722997879939932910386, 0⟩)
  | .score4 => (⟨66782567314615534234487684, 0⟩, ⟨66782591909551410066154738, 0⟩)
  | .residual1 => (⟨71813484433519728040000000, 0⟩, ⟨71813506175587570480000000, 0⟩)
  | .residual2 => (⟨7299266761301275662531894, 0⟩, ⟨7299268676407640656498358, 0⟩)
  | .residual3 => (⟨25411124744664837572099860, 0⟩, ⟨25411130017560132696851434, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨88654143377451589040000000, 0⟩, ⟨88654174316917065200000000, 0⟩)

def priceD5Chunk023_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk040 compactSamplesD5Chunk040_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk041 compactSamplesD5Chunk041_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk041 compactSamplesD5Chunk041_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk041 compactSamplesD5Chunk041_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk042 compactSamplesD5Chunk042_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk042 compactSamplesD5Chunk042_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk042 compactSamplesD5Chunk042_checked ⟨2, by decide⟩]

theorem priceD5Chunk023_ledger : (compactLinkedCheck geometryD5Chunk023 priceD5Chunk023_scores priceD5Chunk023 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk023) 18139852800000000 1823941386) = true := by decide +kernel

theorem priceD5Chunk023_checked : compactChargeCheck geometryD5Chunk023 priceD5Chunk023 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk023_ledger).1

theorem priceD5Chunk023_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk023) 18139852800000000 1823941386 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk023_ledger).2

end Goldbach.DS6.Finite
