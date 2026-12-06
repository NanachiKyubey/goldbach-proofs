import Goldbach.DoubleSieve6Data225GeometryD7Part46B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part132
import Goldbach.DoubleSieve6Data225SamplesD7Part133

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk229 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨45443484173140000000, 0⟩, ⟨45443532960280000000, 0⟩)
  | .score2 => (⟨0, 26616689676181055596⟩, ⟨0, 26616657362898706098⟩)
  | .score3 => (⟨136318091521498457570, 0⟩, ⟨136318244723049448940, 0⟩)
  | .score4 => (⟨460155911915887862146, 0⟩, ⟨460156433351065370492, 0⟩)
  | .residual1 => (⟨45443484173140000000, 0⟩, ⟨45443532960280000000, 0⟩)
  | .residual2 => (⟨26616657362898706098, 0⟩, ⟨26616689676181055596, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨12392329254580000000, 0⟩, ⟨12392343306360000000, 0⟩)

def priceD7Chunk229_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk263 compactSamplesD7Chunk263_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk264 compactSamplesD7Chunk264_checked ⟨0, by decide⟩]

theorem priceD7Chunk229_ledger : (compactLinkedCheck geometryD7Chunk229 priceD7Chunk229_scores priceD7Chunk229 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk229) 9330821018910720000000000000000 678891207821400) = true := by decide +kernel

theorem priceD7Chunk229_checked : compactChargeCheck geometryD7Chunk229 priceD7Chunk229 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk229_ledger).1

theorem priceD7Chunk229_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk229) 9330821018910720000000000000000 678891207821400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk229_ledger).2

def priceD7Chunk230 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 457723456455760000000⟩, ⟨0, 457723373632020000000⟩)
  | .score2 => (⟨0, 569051308836010426360⟩, ⟨0, 569051204205017196050⟩)
  | .score3 => (⟨276259718841713007490, 0⟩, ⟨276259772772571061720, 0⟩)
  | .score4 => (⟨2227145506068799466370, 0⟩, ⟨2227145926890218915080, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨569051204205017196050, 0⟩, ⟨569051308836010426360, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨61851601955060000000, 0⟩, ⟨61851613629680000000, 0⟩)

def priceD7Chunk230_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk265 compactSamplesD7Chunk265_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk266 compactSamplesD7Chunk266_checked ⟨0, by decide⟩]

theorem priceD7Chunk230_ledger : (compactLinkedCheck geometryD7Chunk230 priceD7Chunk230_scores priceD7Chunk230 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk230) 9330821018910720000000000000000 3394456039107000) = true := by decide +kernel

theorem priceD7Chunk230_checked : compactChargeCheck geometryD7Chunk230 priceD7Chunk230 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk230_ledger).1

theorem priceD7Chunk230_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk230) 9330821018910720000000000000000 3394456039107000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk230_ledger).2

end Goldbach.DS6.Finite
