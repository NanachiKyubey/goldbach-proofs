import Goldbach.DoubleSieve6Data225GeometryD6Part06
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part14
import Goldbach.DoubleSieve6Data225SamplesD6Part15
import Goldbach.DoubleSieve6Data225SamplesD6Part16

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk026 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 80336899209126810000000⟩, ⟨0, 80336835107720460000000⟩)
  | .score2 => (⟨0, 424909052820396392404724⟩, ⟨0, 424908767377463352163684⟩)
  | .score3 => (⟨321347340430881840000000, 0⟩, ⟨321347596836507240000000, 0⟩)
  | .score4 => (⟨1077988822273370240942270, 0⟩, ⟨1077989396568208511478550, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨424908767377463352163684, 0⟩, ⟨424909052820396392404724, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨87930321734616820000000, 0⟩, ⟨87930371796719420000000, 0⟩)

def priceD6Chunk026_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk028 compactSamplesD6Chunk028_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk029 compactSamplesD6Chunk029_checked ⟨0, by decide⟩]

theorem priceD6Chunk026_ledger : (compactLinkedCheck geometryD6Chunk026 priceD6Chunk026_scores priceD6Chunk026 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk026) 146932807680000000000000 1105028531820) = true := by decide +kernel

theorem priceD6Chunk026_checked : compactChargeCheck geometryD6Chunk026 priceD6Chunk026 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk026_ledger).1

theorem priceD6Chunk026_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk026) 146932807680000000000000 1105028531820 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk026_ledger).2

def priceD6Chunk027 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 21801087702302730000000⟩, ⟨0, 21801083359159890000000⟩)
  | .score2 => (⟨0, 90434118002449809361492⟩, ⟨0, 90434099986454577501156⟩)
  | .score3 => (⟨65403250077479670000000, 0⟩, ⟨65403263106908190000000, 0⟩)
  | .score4 => (⟨167949030581854518307542, 0⟩, ⟨167949064040128937044094, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨90434099986454577501156, 0⟩, ⟨90434118002449809361492, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨14534055572773260000000, 0⟩, ⟨14534058468201820000000, 0⟩)

def priceD6Chunk027_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk029 compactSamplesD6Chunk029_checked ⟨1, by decide⟩]

theorem priceD6Chunk027_ledger : (compactLinkedCheck geometryD6Chunk027 priceD6Chunk027_scores priceD6Chunk027 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk027) 146932807680000000000000 185412628800) = true := by decide +kernel

theorem priceD6Chunk027_checked : compactChargeCheck geometryD6Chunk027 priceD6Chunk027 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk027_ledger).1

theorem priceD6Chunk027_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk027) 146932807680000000000000 185412628800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk027_ledger).2

def priceD6Chunk028 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 19936682985548580000000⟩, ⟨0, 19936676504579520000000⟩)
  | .score2 => (⟨0, 82700293045566584517832⟩, ⟨0, 82700266161553789121408⟩)
  | .score3 => (⟨39873353009159040000000, 0⟩, ⟨39873365971097160000000, 0⟩)
  | .score4 => (⟨160970152234901005401664, 0⟩, ⟨160970204562708801161756, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨82700266161553789121408, 0⟩, ⟨82700293045566584517832, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨13291117669719680000000, 0⟩, ⟨13291121990365720000000, 0⟩)

def priceD6Chunk028_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk030 compactSamplesD6Chunk030_checked ⟨0, by decide⟩]

theorem priceD6Chunk028_ledger : (compactLinkedCheck geometryD6Chunk028 priceD6Chunk028_scores priceD6Chunk028 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk028) 146932807680000000000000 169022246400) = true := by decide +kernel

theorem priceD6Chunk028_checked : compactChargeCheck geometryD6Chunk028 priceD6Chunk028 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk028_ledger).1

theorem priceD6Chunk028_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk028) 146932807680000000000000 169022246400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk028_ledger).2

def priceD6Chunk029 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 52468806155877150000000⟩, ⟨0, 52468781471059770000000⟩)
  | .score2 => (⟨0, 217648324347003742532860⟩, ⟨0, 217648221950750936483508⟩)
  | .score3 => (⟨252464556712136190000000, 0⟩, ⟨252464679229302660000000, 0⟩)
  | .score4 => (⟨368997063170772571455054, 0⟩, ⟨368997235386073306399586, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨217648221950750936483508, 0⟩, ⟨217648324347003742532860, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨34979187647373180000000, 0⟩, ⟨34979204103918100000000, 0⟩)

def priceD6Chunk029_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk030 compactSamplesD6Chunk030_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk031 compactSamplesD6Chunk031_checked ⟨0, by decide⟩]

theorem priceD6Chunk029_ledger : (compactLinkedCheck geometryD6Chunk029 priceD6Chunk029_scores priceD6Chunk029 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk029) 146932807680000000000000 455463388800) = true := by decide +kernel

theorem priceD6Chunk029_checked : compactChargeCheck geometryD6Chunk029 priceD6Chunk029 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk029_ledger).1

theorem priceD6Chunk029_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk029) 146932807680000000000000 455463388800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk029_ledger).2

end Goldbach.DS6.Finite
