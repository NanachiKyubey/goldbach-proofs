import Goldbach.DoubleSieve6Data225GeometryD7Part47B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part137
import Goldbach.DoubleSieve6Data225SamplesD7Part138

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk234 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 632267122296480000000⟩, ⟨0, 632266995609720000000⟩)
  | .score2 => (⟨0, 1217698699224145609328⟩, ⟨0, 1217698455235019145492⟩)
  | .score3 => (⟨1405037732895655799460, 0⟩, ⟨1405038014421782094640, 0⟩)
  | .score4 => (⟨7703870928200438070924, 0⟩, ⟨7703872471818014393616, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1217698455235019145492, 0⟩, ⟨1217698699224145609328, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨210755665203240000000, 0⟩, ⟨210755707432160000000, 0⟩)

def priceD7Chunk234_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk273 compactSamplesD7Chunk273_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk274 compactSamplesD7Chunk274_checked ⟨0, by decide⟩]

theorem priceD7Chunk234_ledger : (compactLinkedCheck geometryD7Chunk234 priceD7Chunk234_scores priceD7Chunk234 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk234) 9330821018910720000000000000000 11541150532963800) = true := by decide +kernel

theorem priceD7Chunk234_checked : compactChargeCheck geometryD7Chunk234 priceD7Chunk234 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk234_ledger).1

theorem priceD7Chunk234_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk234) 9330821018910720000000000000000 11541150532963800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk234_ledger).2

def priceD7Chunk235 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 296770388897940000000⟩, ⟨0, 296770333087340000000⟩)
  | .score2 => (⟨0, 996451518091732682642⟩, ⟨0, 996451294330684947618⟩)
  | .score3 => (⟨1666901028204115541610, 0⟩, ⟨1666901427910046814850, 0⟩)
  | .score4 => (⟨8171016046400489550206, 0⟩, ⟨8171017972924042144194, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨996451294330684947618, 0⟩, ⟨996451518091732682642, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨222279946750340000000, 0⟩, ⟨222279999110900000000, 0⟩)

def priceD7Chunk235_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk275 compactSamplesD7Chunk275_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk276 compactSamplesD7Chunk276_checked ⟨0, by decide⟩]

theorem priceD7Chunk235_ledger : (compactLinkedCheck geometryD7Chunk235 priceD7Chunk235_scores priceD7Chunk235 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk235) 9330821018910720000000000000000 12220041740785200) = true := by decide +kernel

theorem priceD7Chunk235_checked : compactChargeCheck geometryD7Chunk235 priceD7Chunk235 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk235_ledger).1

theorem priceD7Chunk235_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk235) 9330821018910720000000000000000 12220041740785200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk235_ledger).2

end Goldbach.DS6.Finite
