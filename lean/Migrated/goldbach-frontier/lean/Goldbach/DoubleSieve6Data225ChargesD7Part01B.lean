import Goldbach.DoubleSieve6Data225GeometryD7Part01B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part04
import Goldbach.DoubleSieve6Data225SamplesD7Part05

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk004 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 663781876256320000000⟩, ⟨0, 663781816780240000000⟩)
  | .score2 => (⟨0, 1631880573455607821440⟩, ⟨0, 1631880433001065250560⟩)
  | .score3 => (⟨435687606451620000000, 0⟩, ⟨435687639930960000000, 0⟩)
  | .score4 => (⟨3162462269598983257224, 0⟩, ⟨3162462533689998006560, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1631880433001065250560, 0⟩, ⟨1631880573455607821440, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨62234931269120000000, 0⟩, ⟨62234936474880000000, 0⟩)

def priceD7Chunk004_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk007 compactSamplesD7Chunk007_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk008 compactSamplesD7Chunk008_checked ⟨0, by decide⟩]

theorem priceD7Chunk004_ledger : (compactLinkedCheck geometryD7Chunk004 priceD7Chunk004_scores priceD7Chunk004 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk004) 9330821018910720000000000000000 3510894896087040) = true := by decide +kernel

theorem priceD7Chunk004_checked : compactChargeCheck geometryD7Chunk004 priceD7Chunk004 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk004_ledger).1

theorem priceD7Chunk004_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk004) 9330821018910720000000000000000 3510894896087040 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk004_ledger).2

def priceD7Chunk005 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 674499916527560000000⟩, ⟨0, 674499847565400000000⟩)
  | .score2 => (⟨0, 1885272954405439246190⟩, ⟨0, 1885272772349138224020⟩)
  | .score3 => (⟨661656528386550000000, 0⟩, ⟨661656585720030000000, 0⟩)
  | .score4 => (⟨3972497029259437283256, 0⟩, ⟨3972497399654582396846, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1885272772349138224020, 0⟩, ⟨1885272954405439246190, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨77835427604040000000, 0⟩, ⟨77835434874380000000, 0⟩)

def priceD7Chunk005_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk009 compactSamplesD7Chunk009_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk010 compactSamplesD7Chunk010_checked ⟨0, by decide⟩]

theorem priceD7Chunk005_ledger : (compactLinkedCheck geometryD7Chunk005 priceD7Chunk005_scores priceD7Chunk005 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk005) 9330821018910720000000000000000 4388618620108800) = true := by decide +kernel

theorem priceD7Chunk005_checked : compactChargeCheck geometryD7Chunk005 priceD7Chunk005 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk005_ledger).1

theorem priceD7Chunk005_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk005) 9330821018910720000000000000000 4388618620108800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk005_ledger).2

end Goldbach.DS6.Finite
