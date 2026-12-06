import Goldbach.DoubleSieve6Data225GeometryD7Part48B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part141
import Goldbach.DoubleSieve6Data225SamplesD7Part142
import Goldbach.DoubleSieve6Data225SamplesD7Part143

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk239 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 746416405660620000000⟩, ⟨0, 746416268841520000000⟩)
  | .score2 => (⟨0, 1003459899034475900082⟩, ⟨0, 1003459708321997653784⟩)
  | .score3 => (⟨1231380077254447542840, 0⟩, ⟨1231380328680753438130, 0⟩)
  | .score4 => (⟨8230461153017785345608, 0⟩, ⟨8230462795044427300714, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1003459708321997653784, 0⟩, ⟨1003459899034475900082, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨223896034742960000000, 0⟩, ⟨223896079371220000000, 0⟩)

def priceD7Chunk239_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk282 compactSamplesD7Chunk282_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk283 compactSamplesD7Chunk283_checked ⟨0, by decide⟩]

theorem priceD7Chunk239_ledger : (compactLinkedCheck geometryD7Chunk239 priceD7Chunk239_scores priceD7Chunk239 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk239) 9330821018910720000000000000000 12220041740785200) = true := by decide +kernel

theorem priceD7Chunk239_checked : compactChargeCheck geometryD7Chunk239 priceD7Chunk239 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk239_ledger).1

theorem priceD7Chunk239_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk239) 9330821018910720000000000000000 12220041740785200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk239_ledger).2

def priceD7Chunk240 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 274208021811940000000⟩, ⟨0, 274208009979900000000⟩)
  | .score2 => (⟨0, 448732967382066439094⟩, ⟨0, 448732948020570856122⟩)
  | .score3 => (⟨756261257545283178810, 0⟩, ⟨756261290173028949110, 0⟩)
  | .score4 => (⟨4599894804032201327634, 0⟩, ⟨4599895002492015154238, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨448732948020570856122, 0⟩, ⟨448732967382066439094, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨124655620927140000000, 0⟩, ⟨124655626305340000000, 0⟩)

def priceD7Chunk240_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk284 compactSamplesD7Chunk284_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk285 compactSamplesD7Chunk285_checked ⟨0, by decide⟩]

theorem priceD7Chunk240_ledger : (compactLinkedCheck geometryD7Chunk240 priceD7Chunk240_scores priceD7Chunk240 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk240) 9330821018910720000000000000000 6788912078214000) = true := by decide +kernel

theorem priceD7Chunk240_checked : compactChargeCheck geometryD7Chunk240 priceD7Chunk240 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk240_ledger).1

theorem priceD7Chunk240_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk240) 9330821018910720000000000000000 6788912078214000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk240_ledger).2

end Goldbach.DS6.Finite
