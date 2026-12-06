import Goldbach.DoubleSieve6Data225GeometryD7Part24D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part68
import Goldbach.DoubleSieve6Data225SamplesD7Part69

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk119 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 25018863880000000⟩, ⟨0, 25018863200000000⟩)
  | .score2 => (⟨0, 58377386702873950⟩, ⟨0, 58377385133985430⟩)
  | .score3 => (⟨17513250600000000, 0⟩, ⟨17513251060000000, 0⟩)
  | .score4 => (⟨129277212995488730, 0⟩, ⟨129277216438622998, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨58377385133985430, 0⟩, ⟨58377386702873950, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3002268220000000, 0⟩, ⟨3002268300000000, 0⟩)

def priceD7Chunk119_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk135 compactSamplesD7Chunk135_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk136 compactSamplesD7Chunk136_checked ⟨0, by decide⟩]

theorem priceD7Chunk119_ledger : (compactLinkedCheck geometryD7Chunk119 priceD7Chunk119_scores priceD7Chunk119 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk119) 9330821018910720000000000000000 168743146320) = true := by decide +kernel

theorem priceD7Chunk119_checked : compactChargeCheck geometryD7Chunk119 priceD7Chunk119 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk119_ledger).1

theorem priceD7Chunk119_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk119) 9330821018910720000000000000000 168743146320 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk119_ledger).2

def priceD7Chunk120 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 45036110640000000⟩, ⟨0, 45036109800000000⟩)
  | .score2 => (⟨0, 128436280917803860⟩, ⟨0, 128436278522248950⟩)
  | .score3 => (⟨52542128100000000, 0⟩, ⟨52542129080000000, 0⟩)
  | .score4 => (⟨325379874228925230, 0⟩, ⟨325379880297812964, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨128436278522248950, 0⟩, ⟨128436280917803860, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨7506018300000000, 0⟩, ⟨7506018440000000, 0⟩)

def priceD7Chunk120_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk137 compactSamplesD7Chunk137_checked ⟨0, by decide⟩]

theorem priceD7Chunk120_ledger : (compactLinkedCheck geometryD7Chunk120 priceD7Chunk120_scores priceD7Chunk120 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk120) 9330821018910720000000000000000 421857865800) = true := by decide +kernel

theorem priceD7Chunk120_checked : compactChargeCheck geometryD7Chunk120 priceD7Chunk120 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk120_ledger).1

theorem priceD7Chunk120_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk120) 9330821018910720000000000000000 421857865800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk120_ledger).2

end Goldbach.DS6.Finite
