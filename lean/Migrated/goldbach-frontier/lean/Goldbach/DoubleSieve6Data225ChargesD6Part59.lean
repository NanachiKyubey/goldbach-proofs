import Goldbach.DoubleSieve6Data225GeometryD6Part59
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part122
import Goldbach.DoubleSieve6Data225SamplesD6Part123
import Goldbach.DoubleSieve6Data225SamplesD6Part124

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk291 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1539892550792989600000000⟩, ⟨0, 1539891342786979400000000⟩)
  | .score2 => (⟨0, 342198156411574814190160⟩, ⟨0, 342197887965942414924740⟩)
  | .score3 => (⟨402279381700572660481848, 0⟩, ⟨402279699147814422421164, 0⟩)
  | .score4 => (⟨430969637659308172208444, 0⟩, ⟨430969976554126332327872, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨342197887965942414924740, 0⟩, ⟨342198156411574814190160, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨153989134278697940000000, 0⟩, ⟨153989255079298960000000, 0⟩)

def priceD6Chunk291_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk243 compactSamplesD6Chunk243_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk244 compactSamplesD6Chunk244_checked ⟨0, by decide⟩]

theorem priceD6Chunk291_ledger : (compactLinkedCheck geometryD6Chunk291 priceD6Chunk291_scores priceD6Chunk291 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk291) 146932807680000000000000 2396506199220) = true := by decide +kernel

theorem priceD6Chunk291_checked : compactChargeCheck geometryD6Chunk291 priceD6Chunk291 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk291_ledger).1

theorem priceD6Chunk291_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk291) 146932807680000000000000 2396506199220 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk291_ledger).2

def priceD6Chunk292 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2059051390516330400000000⟩, ⟨0, 2059050816271241600000000⟩)
  | .score2 => (⟨0, 456688648430096859065480⟩, ⟨0, 456688520828321177092280⟩)
  | .score3 => (⟨433199682733370667999006, 0⟩, ⟨433199805770424777625698, 0⟩)
  | .score4 => (⟨530895028210052753706728, 0⟩, ⟨530895177233632402711944, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨456688520828321177092280, 0⟩, ⟨456688648430096859065480, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨205905081627124160000000, 0⟩, ⟨205905139051633040000000, 0⟩)

def priceD6Chunk292_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk244 compactSamplesD6Chunk244_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk245 compactSamplesD6Chunk245_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk245 compactSamplesD6Chunk245_checked ⟨1, by decide⟩]

theorem priceD6Chunk292_ledger : (compactLinkedCheck geometryD6Chunk292 priceD6Chunk292_scores priceD6Chunk292 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk292) 146932807680000000000000 3188642187330) = true := by decide +kernel

theorem priceD6Chunk292_checked : compactChargeCheck geometryD6Chunk292 priceD6Chunk292 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk292_ledger).1

theorem priceD6Chunk292_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk292) 146932807680000000000000 3188642187330 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk292_ledger).2

def priceD6Chunk293 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 628678575313637200000000⟩, ⟨0, 628677980630452000000000⟩)
  | .score2 => (⟨0, 55882471571767328070616⟩, ⟨0, 55882418711104509128560⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨104779684394341354348400, 0⟩, ⟨104779783508225377121240, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨55882418711104509128560, 0⟩, ⟨55882471571767328070616, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨62867798063045200000000, 0⟩, ⟨62867857531363720000000, 0⟩)

def priceD6Chunk293_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk246 compactSamplesD6Chunk246_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk246 compactSamplesD6Chunk246_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk247 compactSamplesD6Chunk247_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk247 compactSamplesD6Chunk247_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk248 compactSamplesD6Chunk248_checked ⟨0, by decide⟩]

theorem priceD6Chunk293_ledger : (compactLinkedCheck geometryD6Chunk293 priceD6Chunk293_scores priceD6Chunk293 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk293) 146932807680000000000000 983321965350) = true := by decide +kernel

theorem priceD6Chunk293_checked : compactChargeCheck geometryD6Chunk293 priceD6Chunk293 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk293_ledger).1

theorem priceD6Chunk293_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk293) 146932807680000000000000 983321965350 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk293_ledger).2

end Goldbach.DS6.Finite
