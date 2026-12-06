import Goldbach.DoubleSieve6Data225GeometryD5Part06B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD5Part12
import Goldbach.DoubleSieve6Data225SamplesD5Part13

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD5Chunk029 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨41677826547689540090000000, 0⟩, ⟨41677834803788472740000000, 0⟩)
  | .score2 => (⟨19384963986235123902996538, 0⟩, ⟨19384969141816309756030012, 0⟩)
  | .score3 => (⟨11989616577854190730000000, 0⟩, ⟨11989617888854398340000000, 0⟩)
  | .score4 => (⟨23747429856831042367285186, 0⟩, ⟨23747438403071121359458988, 0⟩)
  | .residual1 => (⟨41677826547689540090000000, 0⟩, ⟨41677834803788472740000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨29688209969835349360000000, 0⟩, ⟨29688216914934074400000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨24476592033135186580000000, 0⟩, ⟨24476599386794018820000000, 0⟩)

def priceD5Chunk029_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk048 compactSamplesD5Chunk048_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk049 compactSamplesD5Chunk049_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk049 compactSamplesD5Chunk049_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk049 compactSamplesD5Chunk049_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk050 compactSamplesD5Chunk050_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk050 compactSamplesD5Chunk050_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk050 compactSamplesD5Chunk050_checked ⟨2, by decide⟩]

theorem priceD5Chunk029_ledger : (compactLinkedCheck geometryD5Chunk029 priceD5Chunk029_scores priceD5Chunk029 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk029) 18139852800000000 535632984) = true := by decide +kernel

theorem priceD5Chunk029_checked : compactChargeCheck geometryD5Chunk029 priceD5Chunk029 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk029_ledger).1

theorem priceD5Chunk029_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk029) 18139852800000000 535632984 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk029_ledger).2

def priceD5Chunk030 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨94309324769807181660000000, 0⟩, ⟨94309359289387919360000000, 0⟩)
  | .score2 => (⟨40405554739404582576262008, 0⟩, ⟨40405566708699928638813922, 0⟩)
  | .score3 => (⟨22297750805871150140000000, 0⟩, ⟨22297756814279324300000000, 0⟩)
  | .score4 => (⟨54861529659788985229414908, 0⟩, ⟨54861546384266969944080028, 0⟩)
  | .residual1 => (⟨97456570142524041740000000, 0⟩, ⟨97456602270297521000000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨76685084078400949720000000, 0⟩, ⟨76685110250053942060000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨46825342945084041900000000, 0⟩, ⟨46825356718930759300000000, 0⟩)

def priceD5Chunk030_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk051 compactSamplesD5Chunk051_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk051 compactSamplesD5Chunk051_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk051 compactSamplesD5Chunk051_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk052 compactSamplesD5Chunk052_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk052 compactSamplesD5Chunk052_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk052 compactSamplesD5Chunk052_checked ⟨2, by decide⟩]

theorem priceD5Chunk030_ledger : (compactLinkedCheck geometryD5Chunk030 priceD5Chunk030_scores priceD5Chunk030 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk030) 18139852800000000 1063189260) = true := by decide +kernel

theorem priceD5Chunk030_checked : compactChargeCheck geometryD5Chunk030 priceD5Chunk030 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk030_ledger).1

theorem priceD5Chunk030_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk030) 18139852800000000 1063189260 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk030_ledger).2

end Goldbach.DS6.Finite
