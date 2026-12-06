import Goldbach.DoubleSieve6Data225GeometryD6Part21B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part46
import Goldbach.DoubleSieve6Data225SamplesD6Part47

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk104 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 14712625131036439544000⟩, ⟨0, 14712621420857858016750⟩)
  | .score3 => (⟨13081263791055930000000, 0⟩, ⟨13081266589219630000000, 0⟩)
  | .score4 => (⟨26064531335088898501670, 0⟩, ⟨26064537955977559430700, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨14712621420857858016750, 0⟩, ⟨14712625131036439544000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3009400691027940000000, 0⟩, ⟨3009401449928320000000, 0⟩)

def priceD6Chunk104_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk091 compactSamplesD6Chunk091_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk092 compactSamplesD6Chunk092_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk092 compactSamplesD6Chunk092_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk093 compactSamplesD6Chunk093_checked ⟨0, by decide⟩]

theorem priceD6Chunk104_ledger : (compactLinkedCheck geometryD6Chunk104 priceD6Chunk104_scores priceD6Chunk104 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk104) 146932807680000000000000 38554285080) = true := by decide +kernel

theorem priceD6Chunk104_checked : compactChargeCheck geometryD6Chunk104 priceD6Chunk104 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk104_ledger).1

theorem priceD6Chunk104_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk104) 146932807680000000000000 38554285080 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk104_ledger).2

def priceD6Chunk105 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 8687256173969746014250⟩, ⟨0, 8687250447950803835750⟩)
  | .score3 => (⟨11550097626848690000000, 0⟩, ⟨11550105239853310000000, 0⟩)
  | .score4 => (⟨14630118270629448137278, 0⟩, ⟨14630127913765080735122, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨8687250447950803835750, 0⟩, ⟨8687256173969746014250, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1776938096438260000000, 0⟩, ⟨1776939267669740000000, 0⟩)

def priceD6Chunk105_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk093 compactSamplesD6Chunk093_checked ⟨1, by decide⟩]

theorem priceD6Chunk105_ledger : (compactLinkedCheck geometryD6Chunk105 priceD6Chunk105_scores priceD6Chunk105 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk105) 146932807680000000000000 23075175420) = true := by decide +kernel

theorem priceD6Chunk105_checked : compactChargeCheck geometryD6Chunk105 priceD6Chunk105 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk105_ledger).1

theorem priceD6Chunk105_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk105) 146932807680000000000000 23075175420 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk105_ledger).2

end Goldbach.DS6.Finite
