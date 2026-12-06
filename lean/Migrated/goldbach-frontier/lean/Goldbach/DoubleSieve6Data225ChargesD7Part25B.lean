import Goldbach.DoubleSieve6Data225GeometryD7Part25B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part70
import Goldbach.DoubleSieve6Data225SamplesD7Part71

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk122 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 8402244797120000000⟩, ⟨0, 8402244690440000000⟩)
  | .score2 => (⟨0, 56948528510810166704⟩, ⟨0, 56948527787757081698⟩)
  | .score3 => (⟨39910662279590000000, 0⟩, ⟨39910662786320000000, 0⟩)
  | .score4 => (⟨184090812154649930442, 0⟩, ⟨184090814491978652016, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨56948527787757081698, 0⟩, ⟨56948528510810166704, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨4201122345220000000, 0⟩, ⟨4201122398560000000, 0⟩)

def priceD7Chunk122_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk139 compactSamplesD7Chunk139_checked ⟨0, by decide⟩]

theorem priceD7Chunk122_ledger : (compactLinkedCheck geometryD7Chunk122 priceD7Chunk122_scores priceD7Chunk122 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk122) 9330821018910720000000000000000 235021777376400) = true := by decide +kernel

theorem priceD7Chunk122_checked : compactChargeCheck geometryD7Chunk122 priceD7Chunk122 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk122_ledger).1

theorem priceD7Chunk122_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk122) 9330821018910720000000000000000 235021777376400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk122_ledger).2

def priceD7Chunk123 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨2806613667120000000, 0⟩, ⟨2806618795240000000, 0⟩)
  | .score2 => (⟨0, 48307004152049275610⟩, ⟨0, 48306954043408355416⟩)
  | .score3 => (⟨48387364570580000000, 0⟩, ⟨48387418005770000000, 0⟩)
  | .score4 => (⟨185616740147688178304, 0⟩, ⟨185616939261679014666, 0⟩)
  | .residual1 => (⟨2806613667120000000, 0⟩, ⟨2806618795240000000, 0⟩)
  | .residual2 => (⟨48306954043408355416, 0⟩, ⟨48307004152049275610, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨4207491301840000000, 0⟩, ⟨4207495809940000000, 0⟩)

def priceD7Chunk123_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk140 compactSamplesD7Chunk140_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk141 compactSamplesD7Chunk141_checked ⟨0, by decide⟩]

theorem priceD7Chunk123_ledger : (compactLinkedCheck geometryD7Chunk123 priceD7Chunk123_scores priceD7Chunk123 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk123) 9330821018910720000000000000000 235021777376400) = true := by decide +kernel

theorem priceD7Chunk123_checked : compactChargeCheck geometryD7Chunk123 priceD7Chunk123 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk123_ledger).1

theorem priceD7Chunk123_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk123) 9330821018910720000000000000000 235021777376400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk123_ledger).2

end Goldbach.DS6.Finite
