import Goldbach.DoubleSieve6Data225GeometryD6Part22C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part48
import Goldbach.DoubleSieve6Data225SamplesD6Part49

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk109 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 6283794896309777105000⟩, ⟨0, 6283786647126609512500⟩)
  | .score3 => (⟨12422152871854050000000, 0⟩, ⟨12422168564762070000000, 0⟩)
  | .score4 => (⟨10313738357655029732240, 0⟩, ⟨10313751806203449830756, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨6283786647126609512500, 0⟩, ⟨6283794896309777105000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1285320361151000000000, 0⟩, ⟨1285322048484400000000, 0⟩)

def priceD6Chunk109_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk096 compactSamplesD6Chunk096_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk096 compactSamplesD6Chunk096_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk097 compactSamplesD6Chunk097_checked ⟨0, by decide⟩]

theorem priceD6Chunk109_ledger : (compactLinkedCheck geometryD6Chunk109 priceD6Chunk109_scores priceD6Chunk109 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk109) 146932807680000000000000 17330296410) = true := by decide +kernel

theorem priceD6Chunk109_checked : compactChargeCheck geometryD6Chunk109 priceD6Chunk109 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk109_ledger).1

theorem priceD6Chunk109_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk109) 146932807680000000000000 17330296410 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk109_ledger).2

def priceD6Chunk110 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 181651585322985602909676⟩, ⟨0, 181651548649627577151408⟩)
  | .score3 => (⟨166098700138118100000000, 0⟩, ⟨166098735075187920000000, 0⟩)
  | .score4 => (⟨558600381509822136207792, 0⟩, ⟨558600493541211230237334, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨181651548649627577151408, 0⟩, ⟨181651585322985602909676, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨60550544473463280000000, 0⟩, ⟨60550556697921660000000, 0⟩)

def priceD6Chunk110_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk097 compactSamplesD6Chunk097_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk098 compactSamplesD6Chunk098_checked ⟨0, by decide⟩]

theorem priceD6Chunk110_ledger : (compactLinkedCheck geometryD6Chunk110 priceD6Chunk110_scores priceD6Chunk110 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk110) 146932807680000000000000 737329318200) = true := by decide +kernel

theorem priceD6Chunk110_checked : compactChargeCheck geometryD6Chunk110 priceD6Chunk110 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk110_ledger).1

theorem priceD6Chunk110_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk110) 146932807680000000000000 737329318200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk110_ledger).2

end Goldbach.DS6.Finite
