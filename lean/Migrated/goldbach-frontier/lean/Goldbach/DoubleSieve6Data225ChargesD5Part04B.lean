import Goldbach.DoubleSieve6Data225GeometryD5Part04B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD5Part09

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD5Chunk019 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨120014482851455851720000000, 0⟩, ⟨120014567998379774740000000, 0⟩)
  | .score2 => (⟨113110025913460182318695908, 0⟩, ⟨113110104974185972976532874, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨120367522983099008920869206, 0⟩, ⟨120367606078454309577259162, 0⟩)
  | .residual1 => (⟨124532113713615402920000000, 0⟩, ⟨124532197433276743980000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨124532113713615402920000000, 0⟩, ⟨124532197433276743980000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨112811634256803717720000000, 0⟩, ⟨112811713091951628580000000, 0⟩)

def priceD5Chunk019_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk034 compactSamplesD5Chunk034_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk035 compactSamplesD5Chunk035_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk035 compactSamplesD5Chunk035_checked ⟨1, by decide⟩]

theorem priceD5Chunk019_ledger : (compactLinkedCheck geometryD5Chunk019 priceD5Chunk019_scores priceD5Chunk019 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk019) 18139852800000000 2673391464) = true := by decide +kernel

theorem priceD5Chunk019_checked : compactChargeCheck geometryD5Chunk019 priceD5Chunk019 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk019_ledger).1

theorem priceD5Chunk019_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk019) 18139852800000000 2673391464 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk019_ledger).2

def priceD5Chunk020 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 83959643510248312800000000⟩, ⟨0, 83959607608991201440000000⟩)
  | .score2 => (⟨58338281521491513598098646, 0⟩, ⟨58338312955526862139541870, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨87765885186668818392494434, 0⟩, ⟨87765934598789977512379426, 0⟩)
  | .residual1 => (⟨2662549979995067300000000, 0⟩, ⟨2662550126572279100000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨2662549979995067300000000, 0⟩, ⟨2662550126572279100000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨101056880028108517740000000, 0⟩, ⟨101056933089388664880000000, 0⟩)

def priceD5Chunk020_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk035 compactSamplesD5Chunk035_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk036 compactSamplesD5Chunk036_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk036 compactSamplesD5Chunk036_checked ⟨1, by decide⟩]

theorem priceD5Chunk020_ledger : (compactLinkedCheck geometryD5Chunk020 priceD5Chunk020_scores priceD5Chunk020 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk020) 18139852800000000 2398619514) = true := by decide +kernel

theorem priceD5Chunk020_checked : compactChargeCheck geometryD5Chunk020 priceD5Chunk020 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk020_ledger).1

theorem priceD5Chunk020_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk020) 18139852800000000 2398619514 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk020_ledger).2

end Goldbach.DS6.Finite
