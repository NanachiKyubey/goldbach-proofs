import Goldbach.DoubleSieve6Data225GeometryD6Part47
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part100
import Goldbach.DoubleSieve6Data225SamplesD6Part101

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk231 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 356977957046050240000000⟩, ⟨0, 356977841303071040000000⟩)
  | .score2 => (⟨0, 158656809310312940530376⟩, ⟨0, 158656757869008463646296⟩)
  | .score3 => (⟨178488911727089487423224, 0⟩, ⟨178488969598576193848744, 0⟩)
  | .score4 => (⟨178488889415974405981284, 0⟩, ⟨178488947287453878470604, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨158656757869008463646296, 0⟩, ⟨158656809310312940530376, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨44622230162883880000000, 0⟩, ⟨44622244630756280000000, 0⟩)

def priceD6Chunk231_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk199 compactSamplesD6Chunk199_checked ⟨0, by decide⟩]

theorem priceD6Chunk231_ledger : (compactLinkedCheck geometryD6Chunk231 priceD6Chunk231_scores priceD6Chunk231 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk231) 146932807680000000000000 647386757100) = true := by decide +kernel

theorem priceD6Chunk231_checked : compactChargeCheck geometryD6Chunk231 priceD6Chunk231 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk231_ledger).1

theorem priceD6Chunk231_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk231) 146932807680000000000000 647386757100 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk231_ledger).2

def priceD6Chunk232 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 945367382575582410000000⟩, ⟨0, 945367239450650930000000⟩)
  | .score2 => (⟨0, 418621556986304507206360⟩, ⟨0, 418621493546722862444972⟩)
  | .score3 => (⟨467480816370401000524668, 0⟩, ⟨467480887354135632046840, 0⟩)
  | .score4 => (⟨430322508018551525109762, 0⟩, ⟨430322573128820846154192, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨418621493546722862444972, 0⟩, ⟨418621556986304507206360, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨117737339947376660000000, 0⟩, ⟨117737357789765800000000, 0⟩)

def priceD6Chunk232_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk199 compactSamplesD6Chunk199_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk200 compactSamplesD6Chunk200_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk200 compactSamplesD6Chunk200_checked ⟨1, by decide⟩]

theorem priceD6Chunk232_ledger : (compactLinkedCheck geometryD6Chunk232 priceD6Chunk232_scores priceD6Chunk232 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk232) 146932807680000000000000 1703307341700) = true := by decide +kernel

theorem priceD6Chunk232_checked : compactChargeCheck geometryD6Chunk232 priceD6Chunk232 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk232_ledger).1

theorem priceD6Chunk232_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk232) 146932807680000000000000 1703307341700 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk232_ledger).2

def priceD6Chunk233 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 299443739820010740000000⟩, ⟨0, 299443581718798470000000⟩)
  | .score2 => (⟨0, 125257464327146638900248⟩, ⟨0, 125257398193331425760244⟩)
  | .score3 => (⟨123300291309068035440036, 0⟩, ⟨123300356409563485411512, 0⟩)
  | .score4 => (⟨140914602031139609040126, 0⟩, ⟨140914676431697068940292, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨125257398193331425760244, 0⟩, ⟨125257464327146638900248, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨35228656672799820000000, 0⟩, ⟨35228675272942440000000, 0⟩)

def priceD6Chunk233_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk201 compactSamplesD6Chunk201_checked ⟨0, by decide⟩]

theorem priceD6Chunk233_ledger : (compactLinkedCheck geometryD6Chunk233 priceD6Chunk233_scores priceD6Chunk233 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk233) 146932807680000000000000 524920613400) = true := by decide +kernel

theorem priceD6Chunk233_checked : compactChargeCheck geometryD6Chunk233 priceD6Chunk233 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk233_ledger).1

theorem priceD6Chunk233_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk233) 146932807680000000000000 524920613400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk233_ledger).2

end Goldbach.DS6.Finite
