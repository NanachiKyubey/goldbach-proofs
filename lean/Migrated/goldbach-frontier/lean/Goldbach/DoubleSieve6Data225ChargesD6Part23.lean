import Goldbach.DoubleSieve6Data225GeometryD6Part23
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part49
import Goldbach.DoubleSieve6Data225SamplesD6Part50
import Goldbach.DoubleSieve6Data225SamplesD6Part51

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk111 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 204593698511863838481740⟩, ⟨0, 204593659757460903878216⟩)
  | .score3 => (⟨247201687832533320000000, 0⟩, ⟨247201736019745000000000, 0⟩)
  | .score4 => (⟨597298110044408944212244, 0⟩, ⟨597298222463906990751510, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨204593659757460903878216, 0⟩, ⟨204593698511863838481740, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨68197918411515560000000, 0⟩, ⟨68197931329655900000000, 0⟩)

def priceD6Chunk111_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk098 compactSamplesD6Chunk098_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk099 compactSamplesD6Chunk099_checked ⟨0, by decide⟩]

theorem priceD6Chunk111_ledger : (compactLinkedCheck geometryD6Chunk111 priceD6Chunk111_scores priceD6Chunk111 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk111) 146932807680000000000000 839041378920) = true := by decide +kernel

theorem priceD6Chunk111_checked : compactChargeCheck geometryD6Chunk111 priceD6Chunk111 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk111_ledger).1

theorem priceD6Chunk111_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk111) 146932807680000000000000 839041378920 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk111_ledger).2

def priceD6Chunk112 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 135523776423368068347596⟩, ⟨0, 135523737021455875915200⟩)
  | .score3 => (⟨181428446416355400000000, 0⟩, ⟨181428494390412360000000, 0⟩)
  | .score4 => (⟨386286182945981649330000, 0⟩, ⟨386286297783226116602134, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨135523737021455875915200, 0⟩, ⟨135523776423368068347596, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨45174600088632000000000, 0⟩, ⟨45174613222608860000000, 0⟩)

def priceD6Chunk112_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk099 compactSamplesD6Chunk099_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk100 compactSamplesD6Chunk100_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk100 compactSamplesD6Chunk100_checked ⟨1, by decide⟩]

theorem priceD6Chunk112_ledger : (compactLinkedCheck geometryD6Chunk112 priceD6Chunk112_scores priceD6Chunk112 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk112) 146932807680000000000000 557458782120) = true := by decide +kernel

theorem priceD6Chunk112_checked : compactChargeCheck geometryD6Chunk112 priceD6Chunk112 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk112_ledger).1

theorem priceD6Chunk112_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk112) 146932807680000000000000 557458782120 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk112_ledger).2

def priceD6Chunk113 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 170143378524276360125484⟩, ⟨0, 170143356426792961330416⟩)
  | .score3 => (⟨254180656406447200000000, 0⟩, ⟨254180692912748660000000, 0⟩)
  | .score4 => (⟨810572360274440323561892, 0⟩, ⟨810572449994927262810866, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨170143356426792961330416, 0⟩, ⟨170143378524276360125484, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨87093872544790740000000, 0⟩, ⟨87093882630433640000000, 0⟩)

def priceD6Chunk113_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk101 compactSamplesD6Chunk101_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk101 compactSamplesD6Chunk101_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk102 compactSamplesD6Chunk102_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk102 compactSamplesD6Chunk102_checked ⟨1, by decide⟩]

theorem priceD6Chunk113_ledger : (compactLinkedCheck geometryD6Chunk113 priceD6Chunk113_scores priceD6Chunk113 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk113) 146932807680000000000000 1046625472260) = true := by decide +kernel

theorem priceD6Chunk113_checked : compactChargeCheck geometryD6Chunk113 priceD6Chunk113 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk113_ledger).1

theorem priceD6Chunk113_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk113) 146932807680000000000000 1046625472260 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk113_ledger).2

end Goldbach.DS6.Finite
