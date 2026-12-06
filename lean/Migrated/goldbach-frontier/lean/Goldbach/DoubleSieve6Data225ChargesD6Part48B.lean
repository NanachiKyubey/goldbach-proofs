import Goldbach.DoubleSieve6Data225GeometryD6Part48B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part103
import Goldbach.DoubleSieve6Data225SamplesD6Part104

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk239 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3263596668574566880000000⟩, ⟨0, 3263595317558105760000000⟩)
  | .score2 => (⟨0, 1359831401306624770905520⟩, ⟨0, 1359830838383324473649040⟩)
  | .score3 => (⟨1223848162494406721047356, 0⟩, ⟨1223848669125545865635828, 0⟩)
  | .score4 => (⟨1530619472769409137846870, 0⟩, ⟨1530620106393342931675810, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1359830838383324473649040, 0⟩, ⟨1359831401306624770905520, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨407949414694763220000000, 0⟩, ⟨407949583571820860000000, 0⟩)

def priceD6Chunk239_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk206 compactSamplesD6Chunk206_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk206 compactSamplesD6Chunk206_checked ⟨1, by decide⟩]

theorem priceD6Chunk239_ledger : (compactLinkedCheck geometryD6Chunk239 priceD6Chunk239_scores priceD6Chunk239 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk239) 146932807680000000000000 5896659201750) = true := by decide +kernel

theorem priceD6Chunk239_checked : compactChargeCheck geometryD6Chunk239 priceD6Chunk239 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk239_ledger).1

theorem priceD6Chunk239_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk239) 146932807680000000000000 5896659201750 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk239_ledger).2

def priceD6Chunk240 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 689772816876238400000000⟩, ⟨0, 689772621254859680000000⟩)
  | .score2 => (⟨0, 298705490173387183915208⟩, ⟨0, 298705406444220471729724⟩)
  | .score3 => (⟨309515902286971668628508, 0⟩, ⟨309515985636296618094040, 0⟩)
  | .score4 => (⟨323144693384409891502242, 0⟩, ⟨323144782305938957615156, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨298705406444220471729724, 0⟩, ⟨298705490173387183915208, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨86221577656857460000000, 0⟩, ⟨86221602109529800000000, 0⟩)

def priceD6Chunk240_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk207 compactSamplesD6Chunk207_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk207 compactSamplesD6Chunk207_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk208 compactSamplesD6Chunk208_checked ⟨0, by decide⟩]

theorem priceD6Chunk240_ledger : (compactLinkedCheck geometryD6Chunk240 priceD6Chunk240_scores priceD6Chunk240 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk240) 146932807680000000000000 1255982546700) = true := by decide +kernel

theorem priceD6Chunk240_checked : compactChargeCheck geometryD6Chunk240 priceD6Chunk240 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk240_ledger).1

theorem priceD6Chunk240_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk240) 146932807680000000000000 1255982546700 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk240_ledger).2

end Goldbach.DS6.Finite
