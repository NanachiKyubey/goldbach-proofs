import Goldbach.DoubleSieve6Data225GeometryD7Part43
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part116
import Goldbach.DoubleSieve6Data225SamplesD7Part117
import Goldbach.DoubleSieve6Data225SamplesD7Part118

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk211 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 471862239631860000000⟩, ⟨0, 471862110474040000000⟩)
  | .score2 => (⟨0, 581486617805688304038⟩, ⟨0, 581486458641556048932⟩)
  | .score3 => (⟨157287363008587417060, 0⟩, ⟨157287406061192126790, 0⟩)
  | .score4 => (⟨1514826916303788722804, 0⟩, ⟨1514827330941323384286, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨581486458641556048932, 0⟩, ⟨581486617805688304038, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨42896555497640000000, 0⟩, ⟨42896567239260000000, 0⟩)

def priceD7Chunk211_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk231 compactSamplesD7Chunk231_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk232 compactSamplesD7Chunk232_checked ⟨0, by decide⟩]

theorem priceD7Chunk211_ledger : (compactLinkedCheck geometryD7Chunk211 priceD7Chunk211_scores priceD7Chunk211 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk211) 9330821018910720000000000000000 2376119227374900) = true := by decide +kernel

theorem priceD7Chunk211_checked : compactChargeCheck geometryD7Chunk211 priceD7Chunk211 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk211_ledger).1

theorem priceD7Chunk211_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk211) 9330821018910720000000000000000 2376119227374900 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk211_ledger).2

def priceD7Chunk212 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 846028924036360000000⟩, ⟨0, 846028620294960000000⟩)
  | .score2 => (⟨0, 1209774795506868070908⟩, ⟨0, 1209774361171528492968⟩)
  | .score3 => (⟨588532065778567376040, 0⟩, ⟨588532277076894106300, 0⟩)
  | .score4 => (⟨3942474864236731324296, 0⟩, ⟨3942476279678623413356, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1209774361171528492968, 0⟩, ⟨1209774795506868070908, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨110350515743760000000, 0⟩, ⟨110350555362200000000, 0⟩)

def priceD7Chunk212_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk233 compactSamplesD7Chunk233_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk234 compactSamplesD7Chunk234_checked ⟨0, by decide⟩]

theorem priceD7Chunk212_ledger : (compactLinkedCheck geometryD7Chunk212 priceD7Chunk212_scores priceD7Chunk212 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk212) 9330821018910720000000000000000 6110020870392600) = true := by decide +kernel

theorem priceD7Chunk212_checked : compactChargeCheck geometryD7Chunk212 priceD7Chunk212 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk212_ledger).1

theorem priceD7Chunk212_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk212) 9330821018910720000000000000000 6110020870392600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk212_ledger).2

def priceD7Chunk213 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 553005122547660000000⟩, ⟨0, 553004985268700000000⟩)
  | .score2 => (⟨0, 798781622511587352838⟩, ⟨0, 798781419053346874970⟩)
  | .score3 => (⟨399386536783941665930, 0⟩, ⟨399386645401758443070, 0⟩)
  | .score4 => (⟨2635783340408962449930, 0⟩, ⟨2635784032625384418826, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨798781419053346874970, 0⟩, ⟨798781622511587352838, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨73733350004420000000, 0⟩, ⟨73733369341580000000, 0⟩)

def priceD7Chunk213_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk235 compactSamplesD7Chunk235_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk236 compactSamplesD7Chunk236_checked ⟨0, by decide⟩]

theorem priceD7Chunk213_ledger : (compactLinkedCheck geometryD7Chunk213 priceD7Chunk213_scores priceD7Chunk213 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk213) 9330821018910720000000000000000 4073347246928400) = true := by decide +kernel

theorem priceD7Chunk213_checked : compactChargeCheck geometryD7Chunk213 priceD7Chunk213 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk213_ledger).1

theorem priceD7Chunk213_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk213) 9330821018910720000000000000000 4073347246928400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk213_ledger).2

end Goldbach.DS6.Finite
