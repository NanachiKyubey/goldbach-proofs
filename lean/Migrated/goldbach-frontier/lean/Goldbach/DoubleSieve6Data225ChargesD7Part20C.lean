import Goldbach.DoubleSieve6Data225GeometryD7Part20C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part54
import Goldbach.DoubleSieve6Data225SamplesD7Part55

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk098 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 9675231309900000000⟩, ⟨0, 9675231022260000000⟩)
  | .score2 => (⟨0, 43717695540176866650⟩, ⟨0, 43717694240470684710⟩)
  | .score3 => (⟨37088385585330000000, 0⟩, ⟨37088386687950000000, 0⟩)
  | .score4 => (⟨168420655520320513782, 0⟩, ⟨168420660527386209930, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨43717694240470684710, 0⟩, ⟨43717695540176866650, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3225077007420000000, 0⟩, ⟨3225077103300000000, 0⟩)

def priceD7Chunk098_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk108 compactSamplesD7Chunk108_checked ⟨0, by decide⟩]

theorem priceD7Chunk098_ledger : (compactLinkedCheck geometryD7Chunk098 priceD7Chunk098_scores priceD7Chunk098 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk098) 9330821018910720000000000000000 179308370304000) = true := by decide +kernel

theorem priceD7Chunk098_checked : compactChargeCheck geometryD7Chunk098 priceD7Chunk098 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk098_ledger).1

theorem priceD7Chunk098_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk098) 9330821018910720000000000000000 179308370304000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk098_ledger).2

def priceD7Chunk099 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 36596524986720000000⟩, ⟨0, 36596514139740000000⟩)
  | .score2 => (⟨0, 422892992608554789360⟩, ⟨0, 422892867265729626870⟩)
  | .score3 => (⟨475754683816620000000, 0⟩, ⟨475754824827360000000, 0⟩)
  | .score4 => (⟨1919283481410615449082, 0⟩, ⟨1919284050274345412496, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨422892867265729626870, 0⟩, ⟨422892992608554789360, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨36596514139740000000, 0⟩, ⟨36596524986720000000, 0⟩)

def priceD7Chunk099_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk109 compactSamplesD7Chunk109_checked ⟨0, by decide⟩]

theorem priceD7Chunk099_ledger : (compactLinkedCheck geometryD7Chunk099 priceD7Chunk099_scores priceD7Chunk099 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk099) 9330821018910720000000000000000 2036430777024000) = true := by decide +kernel

theorem priceD7Chunk099_checked : compactChargeCheck geometryD7Chunk099 priceD7Chunk099 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk099_ledger).1

theorem priceD7Chunk099_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk099) 9330821018910720000000000000000 2036430777024000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk099_ledger).2

end Goldbach.DS6.Finite
