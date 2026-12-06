import Goldbach.DoubleSieve6Data225GeometryD6Part04
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part10
import Goldbach.DoubleSieve6Data225SamplesD6Part11

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk016 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 207888411432333485670680⟩, ⟨0, 207888382508427888770256⟩)
  | .score3 => (⟨284014855862152380000000, 0⟩, ⟨284014885270843650000000, 0⟩)
  | .score4 => (⟨355133576918999036397864, 0⟩, ⟨355133630072680853375020, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨207888382508427888770256, 0⟩, ⟨207888411432333485670680, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨33410641613771760000000, 0⟩, ⟨33410646262257800000000, 0⟩)

def priceD6Chunk016_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk019 compactSamplesD6Chunk019_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk020 compactSamplesD6Chunk020_checked ⟨0, by decide⟩]

theorem priceD6Chunk016_ledger : (compactLinkedCheck geometryD6Chunk016 priceD6Chunk016_scores priceD6Chunk016 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk016) 146932807680000000000000 435331001670) = true := by decide +kernel

theorem priceD6Chunk016_checked : compactChargeCheck geometryD6Chunk016 priceD6Chunk016 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk016_ledger).1

theorem priceD6Chunk016_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk016) 146932807680000000000000 435331001670 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk016_ledger).2

def priceD6Chunk017 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 115714261037966581205424⟩, ⟨0, 115714217572124277818852⟩)
  | .score3 => (⟨195267793062062910000000, 0⟩, ⟨195267866410690920000000, 0⟩)
  | .score4 => (⟨183902926692167492718958, 0⟩, ⟨183902995771799870224296, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨115714217572124277818852, 0⟩, ⟨115714261037966581205424, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨18596932672577420000000, 0⟩, ⟨18596939658161040000000, 0⟩)

def priceD6Chunk017_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk020 compactSamplesD6Chunk020_checked ⟨1, by decide⟩]

theorem priceD6Chunk017_ledger : (compactLinkedCheck geometryD6Chunk017 priceD6Chunk017_scores priceD6Chunk017 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk017) 146932807680000000000000 246023558700) = true := by decide +kernel

theorem priceD6Chunk017_checked : compactChargeCheck geometryD6Chunk017 priceD6Chunk017 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk017_ledger).1

theorem priceD6Chunk017_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk017) 146932807680000000000000 246023558700 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk017_ledger).2

def priceD6Chunk018 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 77928466595973273226468⟩, ⟨0, 77928456054442563777056⟩)
  | .score3 => (⟨112717974751647840000000, 0⟩, ⟨112717989999223020000000, 0⟩)
  | .score4 => (⟨130808464508232015759280, 0⟩, ⟨130808482202942208735590, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨77928456054442563777056, 0⟩, ⟨77928466595973273226468, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨12524219416849760000000, 0⟩, ⟨12524221111024780000000, 0⟩)

def priceD6Chunk018_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk021 compactSamplesD6Chunk021_checked ⟨0, by decide⟩]

theorem priceD6Chunk018_ledger : (compactLinkedCheck geometryD6Chunk018 priceD6Chunk018_scores priceD6Chunk018 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk018) 146932807680000000000000 163152657750) = true := by decide +kernel

theorem priceD6Chunk018_checked : compactChargeCheck geometryD6Chunk018 priceD6Chunk018 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk018_ledger).1

theorem priceD6Chunk018_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk018) 146932807680000000000000 163152657750 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk018_ledger).2

def priceD6Chunk019 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 195220838737996473448244⟩, ⟨0, 195220750489938005428216⟩)
  | .score3 => (⟨398174197486404930000000, 0⟩, ⟨398174375299713240000000, 0⟩)
  | .score4 => (⟨284802579460020653409404, 0⟩, ⟨284802709009648492836238, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨195220750489938005428216, 0⟩, ⟨195220838737996473448244, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨31374771651448360000000, 0⟩, ⟨31374785834175740000000, 0⟩)

def priceD6Chunk019_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk021 compactSamplesD6Chunk021_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk022 compactSamplesD6Chunk022_checked ⟨0, by decide⟩]

theorem priceD6Chunk019_ledger : (compactLinkedCheck geometryD6Chunk019 priceD6Chunk019_scores priceD6Chunk019 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk019) 146932807680000000000000 419979437850) = true := by decide +kernel

theorem priceD6Chunk019_checked : compactChargeCheck geometryD6Chunk019 priceD6Chunk019 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk019_ledger).1

theorem priceD6Chunk019_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk019) 146932807680000000000000 419979437850 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk019_ledger).2

end Goldbach.DS6.Finite
