import Goldbach.DoubleSieve6Data225GeometryD6Part21
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part43
import Goldbach.DoubleSieve6Data225SamplesD6Part44
import Goldbach.DoubleSieve6Data225SamplesD6Part45
import Goldbach.DoubleSieve6Data225SamplesD6Part46

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk101 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 60938965850903380000000⟩, ⟨0, 60938959504291360000000⟩)
  | .score2 => (⟨0, 37784332676432971242260⟩, ⟨0, 37784328754545798178984⟩)
  | .score3 => (⟨11930836377672320000000, 0⟩, ⟨11930837594701820000000, 0⟩)
  | .score4 => (⟨37784322682062808015344, 0⟩, ⟨37784326603949350775160, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨37784328754545798178984, 0⟩, ⟨37784332676432971242260, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨6072482990163640, 0⟩, ⟨6072483620467100, 0⟩)
  | .rough => (⟨6072482990163640000000, 0⟩, ⟨6072483620467100000000, 0⟩)

def priceD6Chunk101_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk085 compactSamplesD6Chunk085_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk086 compactSamplesD6Chunk086_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk086 compactSamplesD6Chunk086_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk087 compactSamplesD6Chunk087_checked ⟨0, by decide⟩]

theorem priceD6Chunk101_ledger : (compactLinkedCheck geometryD6Chunk101 priceD6Chunk101_scores priceD6Chunk101 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk101) 146932807680000000000000 91328277600) = true := by decide +kernel

theorem priceD6Chunk101_checked : compactChargeCheck geometryD6Chunk101 priceD6Chunk101 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk101_ledger).1

theorem priceD6Chunk101_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk101) 146932807680000000000000 91328277600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk101_ledger).2

def priceD6Chunk102 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 69686565170432000000000⟩, ⟨0, 69686543643115080000000⟩)
  | .score2 => (⟨0, 39311353250306744814720⟩, ⟨0, 39311341112779064797960⟩)
  | .score3 => (⟨6128205411804120000000, 0⟩, ⟨6128207292582400000000, 0⟩)
  | .score4 => (⟨39311334794883310221360, 0⟩, ⟨39311346932409039563520, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨39311341112779064797960, 0⟩, ⟨39311353250306744814720, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨6317895754576600, 0⟩, ⟨6317897705251200, 0⟩)
  | .rough => (⟨6317895754576600000000, 0⟩, ⟨6317897705251200000000, 0⟩)

def priceD6Chunk102_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk087 compactSamplesD6Chunk087_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk088 compactSamplesD6Chunk088_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk088 compactSamplesD6Chunk088_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk089 compactSamplesD6Chunk089_checked ⟨0, by decide⟩]

theorem priceD6Chunk102_ledger : (compactLinkedCheck geometryD6Chunk102 priceD6Chunk102_scores priceD6Chunk102 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk102) 146932807680000000000000 95321620800) = true := by decide +kernel

theorem priceD6Chunk102_checked : compactChargeCheck geometryD6Chunk102 priceD6Chunk102 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk102_ledger).1

theorem priceD6Chunk102_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk102) 146932807680000000000000 95321620800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk102_ledger).2

def priceD6Chunk103 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 70025891604064560000000⟩, ⟨0, 70025883223337760000000⟩)
  | .score2 => (⟨0, 39253261578559508126078⟩, ⟨0, 39253257200354908127738⟩)
  | .score3 => (⟨2709404231444190000000, 0⟩, ⟨2709404261491230000000, 0⟩)
  | .score4 => (⟨41904834983322357030234, 0⟩, ⟨41904839390932073434290, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨39253257200354908127738, 0⟩, ⟨39253261578559508126078, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨5835490268611480, 0⟩, ⟨5835490967005380, 0⟩)
  | .rough => (⟨6437580097821300000000, 0⟩, ⟨6437580802892320000000, 0⟩)

def priceD6Chunk103_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk089 compactSamplesD6Chunk089_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk090 compactSamplesD6Chunk090_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk090 compactSamplesD6Chunk090_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk091 compactSamplesD6Chunk091_checked ⟨0, by decide⟩]

theorem priceD6Chunk103_ledger : (compactLinkedCheck geometryD6Chunk103 priceD6Chunk103_scores priceD6Chunk103 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk103) 146932807680000000000000 96147639600) = true := by decide +kernel

theorem priceD6Chunk103_checked : compactChargeCheck geometryD6Chunk103 priceD6Chunk103 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk103_ledger).1

theorem priceD6Chunk103_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk103) 146932807680000000000000 96147639600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk103_ledger).2

end Goldbach.DS6.Finite
