import Goldbach.DoubleSieve6Data225GeometryD6Part29
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part63
import Goldbach.DoubleSieve6Data225SamplesD6Part64

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk141 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 979810335038939500000000⟩, ⟨0, 979809420507037400000000⟩)
  | .score2 => (⟨0, 914489358625311921911080⟩, ⟨0, 914488505062471557935696⟩)
  | .score3 => (⟨979809400910848989859252, 0⟩, ⟨979810315442732799221210, 0⟩)
  | .score4 => (⟨914488485466283147794948, 0⟩, ⟨914489339029105221132290, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨914488505062471557935696, 0⟩, ⟨914489358625311921911080, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨19596188410140748, 0⟩, ⟨19596206700778790, 0⟩)
  | .rough => (⟨195961884101407480000000, 0⟩, ⟨195962067007787900000000, 0⟩)

def priceD6Chunk141_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk125 compactSamplesD6Chunk125_checked ⟨1, by decide⟩]

theorem priceD6Chunk141_ledger : (compactLinkedCheck geometryD6Chunk141 priceD6Chunk141_scores priceD6Chunk141 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk141) 146932807680000000000000 2713051814850) = true := by decide +kernel

theorem priceD6Chunk141_checked : compactChargeCheck geometryD6Chunk141 priceD6Chunk141 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk141_ledger).1

theorem priceD6Chunk141_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk141) 146932807680000000000000 2713051814850 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk141_ledger).2

def priceD6Chunk142 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1019871121054466200000000⟩, ⟨0, 1019870736596179400000000⟩)
  | .score2 => (⟨0, 904490814985935390401928⟩, ⟨0, 904490459939063048979984⟩)
  | .score3 => (⟨825232867100065518076412, 0⟩, ⟨825233254209793948910676, 0⟩)
  | .score4 => (⟨1009350072469199258436420, 0⟩, ⟨1009350451104113621521316, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨904490459939063048979984, 0⟩, ⟨904490814985935390401928, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨3722169994993642, 0⟩, ⟨3722173927958154, 0⟩)
  | .rough => (⟨203974147319235880000000, 0⟩, ⟨203974224210893240000000, 0⟩)

def priceD6Chunk142_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk126 compactSamplesD6Chunk126_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk126 compactSamplesD6Chunk126_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk127 compactSamplesD6Chunk127_checked ⟨0, by decide⟩]

theorem priceD6Chunk142_ledger : (compactLinkedCheck geometryD6Chunk142 priceD6Chunk142_scores priceD6Chunk142 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk142) 146932807680000000000000 2773674006300) = true := by decide +kernel

theorem priceD6Chunk142_checked : compactChargeCheck geometryD6Chunk142 priceD6Chunk142 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk142_ledger).1

theorem priceD6Chunk142_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk142) 146932807680000000000000 2773674006300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk142_ledger).2

def priceD6Chunk143 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 438674678832945000000000⟩, ⟨0, 438674538252120700000000⟩)
  | .score2 => (⟨0, 404013199251567982603936⟩, ⟨0, 404013068654653112762252⟩)
  | .score3 => (⟨424458438776288063773074, 0⟩, ⟨424458577637679777603084, 0⟩)
  | .score4 => (⟨407219016895510494294846, 0⟩, ⟨407219147838251605143880, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨404013068654653112762252, 0⟩, ⟨404013199251567982603936, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨8173192687707566, 0⟩, ⟨8173195434569436, 0⟩)
  | .rough => (⟨86734410854866060000000, 0⟩, ⟨86734438863106560000000, 0⟩)

def priceD6Chunk143_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk127 compactSamplesD6Chunk127_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk128 compactSamplesD6Chunk128_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk128 compactSamplesD6Chunk128_checked ⟨1, by decide⟩]

theorem priceD6Chunk143_ledger : (compactLinkedCheck geometryD6Chunk143 priceD6Chunk143_scores priceD6Chunk143 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk143) 146932807680000000000000 1192884607800) = true := by decide +kernel

theorem priceD6Chunk143_checked : compactChargeCheck geometryD6Chunk143 priceD6Chunk143 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk143_ledger).1

theorem priceD6Chunk143_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk143) 146932807680000000000000 1192884607800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk143_ledger).2

end Goldbach.DS6.Finite
