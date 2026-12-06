import Goldbach.DoubleSieve6Data225GeometryD6Part20B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part41
import Goldbach.DoubleSieve6Data225SamplesD6Part42
import Goldbach.DoubleSieve6Data225SamplesD6Part43

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk099 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 61436136368337660000000⟩, ⟨0, 61436120914240200000000⟩)
  | .score2 => (⟨0, 42474354810608863978644⟩, ⟨0, 42474344126297356198680⟩)
  | .score3 => (⟨20478706971413400000000, 0⟩, ⟨20478712122779220000000, 0⟩)
  | .score4 => (⟨42474337300061699060880, 0⟩, ⟨42474347984371489718904, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨42474344126297356198680, 0⟩, ⟨42474354810608863978644, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨6826235657137800, 0⟩, ⟨6826237374259740, 0⟩)
  | .rough => (⟨6826235657137800000000, 0⟩, ⟨6826237374259740000000, 0⟩)

def priceD6Chunk099_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk081 compactSamplesD6Chunk081_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk082 compactSamplesD6Chunk082_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk082 compactSamplesD6Chunk082_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk083 compactSamplesD6Chunk083_checked ⟨0, by decide⟩]

theorem priceD6Chunk099_ledger : (compactLinkedCheck geometryD6Chunk099 priceD6Chunk099_scores priceD6Chunk099 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk099) 146932807680000000000000 102219213600) = true := by decide +kernel

theorem priceD6Chunk099_checked : compactChargeCheck geometryD6Chunk099 priceD6Chunk099 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk099_ledger).1

theorem priceD6Chunk099_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk099) 146932807680000000000000 102219213600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk099_ledger).2

def priceD6Chunk100 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 6441659717100200000000⟩, ⟨0, 6441657852533400000000⟩)
  | .score2 => (⟨0, 4008142778993103670412⟩, ⟨0, 4008141618818508366804⟩)
  | .score3 => (⟨1288331570506680000000, 0⟩, ⟨1288331943420040000000, 0⟩)
  | .score4 => (⟨4008140974652723113464, 0⟩, ⟨4008142134827131960392, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4008141618818508366804, 0⟩, ⟨4008142778993103670412, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨644165785253340, 0⟩, ⟨644165971710020, 0⟩)
  | .rough => (⟨644165785253340000000, 0⟩, ⟨644165971710020000000, 0⟩)

def priceD6Chunk100_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk083 compactSamplesD6Chunk083_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk084 compactSamplesD6Chunk084_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk084 compactSamplesD6Chunk084_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk085 compactSamplesD6Chunk085_checked ⟨0, by decide⟩]

theorem priceD6Chunk100_ledger : (compactLinkedCheck geometryD6Chunk100 priceD6Chunk100_scores priceD6Chunk100 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk100) 146932807680000000000000 9801842400) = true := by decide +kernel

theorem priceD6Chunk100_checked : compactChargeCheck geometryD6Chunk100 priceD6Chunk100 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk100_ledger).1

theorem priceD6Chunk100_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk100) 146932807680000000000000 9801842400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk100_ledger).2

end Goldbach.DS6.Finite
