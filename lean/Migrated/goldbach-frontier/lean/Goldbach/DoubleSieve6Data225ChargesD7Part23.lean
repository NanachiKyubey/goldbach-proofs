import Goldbach.DoubleSieve6Data225GeometryD7Part23
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part64
import Goldbach.DoubleSieve6Data225SamplesD7Part65

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk111 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 4524696200000000⟩, ⟨0, 4524696120000000⟩)
  | .score2 => (⟨0, 31672862766963930⟩, ⟨0, 31672862206964118⟩)
  | .score3 => (⟨22623480600000000, 0⟩, ⟨22623481000000000, 0⟩)
  | .score4 => (⟨99076462150208550, 0⟩, ⟨99076463901954250, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨31672862206964118, 0⟩, ⟨31672862766963930, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨2262348060000000, 0⟩, ⟨2262348100000000, 0⟩)

def priceD7Chunk111_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk127 compactSamplesD7Chunk127_checked ⟨0, by decide⟩]

theorem priceD7Chunk111_ledger : (compactLinkedCheck geometryD7Chunk111 priceD7Chunk111_scores priceD7Chunk111 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk111) 9330821018910720000000000000000 126557359740) = true := by decide +kernel

theorem priceD7Chunk111_checked : compactChargeCheck geometryD7Chunk111 priceD7Chunk111 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk111_ledger).1

theorem priceD7Chunk111_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk111) 9330821018910720000000000000000 126557359740 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk111_ledger).2

def priceD7Chunk112 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 9309395685680000000⟩, ⟨0, 9309395507120000000⟩)
  | .score2 => (⟨0, 35168817414237751230⟩, ⟨0, 35168816739677957070⟩)
  | .score3 => (⟨18618791014240000000, 0⟩, ⟨18618791371360000000, 0⟩)
  | .score4 => (⟨101465926800902403242, 0⟩, ⟨101465928747082031738, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨35168816739677957070, 0⟩, ⟨35168817414237751230, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨2327348876780000000, 0⟩, ⟨2327348921420000000, 0⟩)

def priceD7Chunk112_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk128 compactSamplesD7Chunk128_checked ⟨0, by decide⟩]

theorem priceD7Chunk112_ledger : (compactLinkedCheck geometryD7Chunk112 priceD7Chunk112_scores priceD7Chunk112 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk112) 9330821018910720000000000000000 130356725165100) = true := by decide +kernel

theorem priceD7Chunk112_checked : compactChargeCheck geometryD7Chunk112 priceD7Chunk112 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk112_ledger).1

theorem priceD7Chunk112_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk112) 9330821018910720000000000000000 130356725165100 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk112_ledger).2

def priceD7Chunk113 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 9322788708000000000⟩, ⟨0, 9322788405480000000⟩)
  | .score2 => (⟨0, 63187768430619618600⟩, ⟨0, 63187766380206989466⟩)
  | .score3 => (⟨44283244926030000000, 0⟩, ⟨44283246363000000000, 0⟩)
  | .score4 => (⟨204259665403875874914, 0⟩, ⟨204259672032003779400, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨63187766380206989466, 0⟩, ⟨63187768430619618600, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨4661394202740000000, 0⟩, ⟨4661394354000000000, 0⟩)

def priceD7Chunk113_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk129 compactSamplesD7Chunk129_checked ⟨0, by decide⟩]

theorem priceD7Chunk113_ledger : (compactLinkedCheck geometryD7Chunk113 priceD7Chunk113_scores priceD7Chunk113 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk113) 9330821018910720000000000000000 260713450330200) = true := by decide +kernel

theorem priceD7Chunk113_checked : compactChargeCheck geometryD7Chunk113 priceD7Chunk113 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk113_ledger).1

theorem priceD7Chunk113_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk113) 9330821018910720000000000000000 260713450330200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk113_ledger).2

def priceD7Chunk114 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 83986017771943488962⟩, ⟨0, 83986015355864435260⟩)
  | .score3 => (⟨76987210896200000000, 0⟩, ⟨76987213110940000000, 0⟩)
  | .score4 => (⟨308240403250952469860, 0⟩, ⟨308240412118299951982, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨83986015355864435260, 0⟩, ⟨83986017771943488962, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨6998837354200000000, 0⟩, ⟨6998837555540000000, 0⟩)

def priceD7Chunk114_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk130 compactSamplesD7Chunk130_checked ⟨0, by decide⟩]

theorem priceD7Chunk114_ledger : (compactLinkedCheck geometryD7Chunk114 priceD7Chunk114_scores priceD7Chunk114 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk114) 9330821018910720000000000000000 391070175495300) = true := by decide +kernel

theorem priceD7Chunk114_checked : compactChargeCheck geometryD7Chunk114 priceD7Chunk114 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk114_ledger).1

theorem priceD7Chunk114_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk114) 9330821018910720000000000000000 391070175495300 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk114_ledger).2

end Goldbach.DS6.Finite
