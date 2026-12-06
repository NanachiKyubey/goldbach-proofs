import Goldbach.DoubleSieve6Data225GeometryD7Part44
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part121
import Goldbach.DoubleSieve6Data225SamplesD7Part122
import Goldbach.DoubleSieve6Data225SamplesD7Part123

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk216 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 663414304910720000000⟩, ⟨0, 663414118518100000000⟩)
  | .score2 => (⟨0, 1130171299235748903456⟩, ⟨0, 1130170970817172085650⟩)
  | .score3 => (⟨794294628586308333610, 0⟩, ⟨794294871708942218720, 0⟩)
  | .score4 => (⟨4423077937964484535830, 0⟩, ⟨4423079260526273325952, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1130170970817172085650, 0⟩, ⟨1130171299235748903456, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨122836549998340000000, 0⟩, ⟨122836586687680000000, 0⟩)

def priceD7Chunk216_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk241 compactSamplesD7Chunk241_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk242 compactSamplesD7Chunk242_checked ⟨0, by decide⟩]

theorem priceD7Chunk216_ledger : (compactLinkedCheck geometryD7Chunk216 priceD7Chunk216_scores priceD7Chunk216 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk216) 9330821018910720000000000000000 6788912078214000) = true := by decide +kernel

theorem priceD7Chunk216_checked : compactChargeCheck geometryD7Chunk216 priceD7Chunk216 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk216_ledger).1

theorem priceD7Chunk216_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk216) 9330821018910720000000000000000 6788912078214000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk216_ledger).2

def priceD7Chunk217 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 812129082934080000000⟩, ⟨0, 812128820188680000000⟩)
  | .score2 => (⟨0, 1739086014924750132444⟩, ⟨0, 1739085454337331567504⟩)
  | .score3 => (⟨1624225140218303868600, 0⟩, ⟨1624225661934291994260, 0⟩)
  | .score4 => (⟨8022863561023450742628, 0⟩, ⟨8022866141572778514888, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1739085454337331567504, 0⟩, ⟨1739086014924750132444, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨221486136788400000000, 0⟩, ⟨221486208034440000000, 0⟩)

def priceD7Chunk217_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk243 compactSamplesD7Chunk243_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk244 compactSamplesD7Chunk244_checked ⟨0, by decide⟩]

theorem priceD7Chunk217_ledger : (compactLinkedCheck geometryD7Chunk217 priceD7Chunk217_scores priceD7Chunk217 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk217) 9330821018910720000000000000000 12220041740785200) = true := by decide +kernel

theorem priceD7Chunk217_checked : compactChargeCheck geometryD7Chunk217 priceD7Chunk217 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk217_ledger).1

theorem priceD7Chunk217_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk217) 9330821018910720000000000000000 12220041740785200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk217_ledger).2

def priceD7Chunk218 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 645083002867780000000⟩, ⟨0, 645082817579900000000⟩)
  | .score2 => (⟨0, 1474171380369080518994⟩, ⟨0, 1474170933580753254150⟩)
  | .score3 => (⟨1460266534649576196590, 0⟩, ⟨1460266996911259440730, 0⟩)
  | .score4 => (⟨7053357690397681062370, 0⟩, ⟨7053359887703270134798, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1474170933580753254150, 0⟩, ⟨1474171380369080518994, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨194488142820460000000, 0⟩, ⟨194488203355620000000, 0⟩)

def priceD7Chunk218_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk245 compactSamplesD7Chunk245_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk246 compactSamplesD7Chunk246_checked ⟨0, by decide⟩]

theorem priceD7Chunk218_ledger : (compactLinkedCheck geometryD7Chunk218 priceD7Chunk218_scores priceD7Chunk218 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk218) 9330821018910720000000000000000 10749110790505500) = true := by decide +kernel

theorem priceD7Chunk218_checked : compactChargeCheck geometryD7Chunk218 priceD7Chunk218 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk218_ledger).1

theorem priceD7Chunk218_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk218) 9330821018910720000000000000000 10749110790505500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk218_ledger).2

end Goldbach.DS6.Finite
