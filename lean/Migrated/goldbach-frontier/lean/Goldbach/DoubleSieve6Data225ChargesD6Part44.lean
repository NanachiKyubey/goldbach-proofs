import Goldbach.DoubleSieve6Data225GeometryD6Part44
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part89
import Goldbach.DoubleSieve6Data225SamplesD6Part90
import Goldbach.DoubleSieve6Data225SamplesD6Part91
import Goldbach.DoubleSieve6Data225SamplesD6Part92
import Goldbach.DoubleSieve6Data225SamplesD6Part93

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk216 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 240547347308857080000000⟩, ⟨0, 240547266621482880000000⟩)
  | .score2 => (⟨0, 285093059710778316588384⟩, ⟨0, 285092964081328862836224⟩)
  | .score3 => (⟨433397198907029759283904, 0⟩, ⟨433397326057127989704764, 0⟩)
  | .score4 => (⟨571115449971399412900932, 0⟩, ⟨571115637021899662780288, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨285092964081328862836224, 0⟩, ⟨285093059710778316588384, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨80182422207160960000000, 0⟩, ⟨80182449102952360000000, 0⟩)

def priceD6Chunk216_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk178 compactSamplesD6Chunk178_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk178 compactSamplesD6Chunk178_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk179 compactSamplesD6Chunk179_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk179 compactSamplesD6Chunk179_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk180 compactSamplesD6Chunk180_checked ⟨0, by decide⟩]

theorem priceD6Chunk216_ledger : (compactLinkedCheck geometryD6Chunk216 priceD6Chunk216_scores priceD6Chunk216 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk216) 146932807680000000000000 1060962542100) = true := by decide +kernel

theorem priceD6Chunk216_checked : compactChargeCheck geometryD6Chunk216 priceD6Chunk216 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk216_ledger).1

theorem priceD6Chunk216_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk216) 146932807680000000000000 1060962542100 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk216_ledger).2

def priceD6Chunk217 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 386123279153173440000000⟩, ⟨0, 386123231645045220000000⟩)
  | .score2 => (⟨0, 184957557203900276502762⟩, ⟨0, 184957536824592788833446⟩)
  | .score3 => (⟨202028201282804071831826, 0⟩, ⟨202028229794926368227552, 0⟩)
  | .score4 => (⟨797833288798654932140754, 0⟩, ⟨797833387900236510185876, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨184957536824592788833446, 0⟩, ⟨184957557203900276502762, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨128707743881681740000000, 0⟩, ⟨128707759717724480000000, 0⟩)

def priceD6Chunk217_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk180 compactSamplesD6Chunk180_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk181 compactSamplesD6Chunk181_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk181 compactSamplesD6Chunk181_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk182 compactSamplesD6Chunk182_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk182 compactSamplesD6Chunk182_checked ⟨1, by decide⟩]

theorem priceD6Chunk217_ledger : (compactLinkedCheck geometryD6Chunk217 priceD6Chunk217_scores priceD6Chunk217 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk217) 146932807680000000000000 1622648593800) = true := by decide +kernel

theorem priceD6Chunk217_checked : compactChargeCheck geometryD6Chunk217 priceD6Chunk217 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk217_ledger).1

theorem priceD6Chunk217_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk217) 146932807680000000000000 1622648593800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk217_ledger).2

def priceD6Chunk218 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 684361357943806320000000⟩, ⟨0, 684361225473983120000000⟩)
  | .score2 => (⟨0, 608321009356768878455952⟩, ⟨0, 608320891605853191960432⟩)
  | .score3 => (⟨583965620313863463150422, 0⟩, ⟨583965733952640231404842, 0⟩)
  | .score4 => (⟨1176534130427109062613818, 0⟩, ⟨1176534358314783241485262, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨608320891605853191960432, 0⟩, ⟨608321009356768878455952, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨171090306368495780000000, 0⟩, ⟨171090339485951580000000, 0⟩)

def priceD6Chunk218_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk183 compactSamplesD6Chunk183_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk183 compactSamplesD6Chunk183_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk184 compactSamplesD6Chunk184_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk184 compactSamplesD6Chunk184_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk185 compactSamplesD6Chunk185_checked ⟨0, by decide⟩]

theorem priceD6Chunk218_ledger : (compactLinkedCheck geometryD6Chunk218 priceD6Chunk218_scores priceD6Chunk218 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk218) 146932807680000000000000 2246744206800) = true := by decide +kernel

theorem priceD6Chunk218_checked : compactChargeCheck geometryD6Chunk218 priceD6Chunk218 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk218_ledger).1

theorem priceD6Chunk218_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk218) 146932807680000000000000 2246744206800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk218_ledger).2

end Goldbach.DS6.Finite
