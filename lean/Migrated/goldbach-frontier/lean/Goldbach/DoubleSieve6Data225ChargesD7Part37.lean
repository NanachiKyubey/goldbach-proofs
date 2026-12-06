import Goldbach.DoubleSieve6Data225GeometryD7Part37
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part100
import Goldbach.DoubleSieve6Data225SamplesD7Part101

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk181 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨692311435147920000000, 0⟩, ⟨692312155213000000000, 0⟩)
  | .score2 => (⟨0, 1010994616153763767000⟩, ⟨0, 1010993564631103535280⟩)
  | .score3 => (⟨2076934305443760000000, 0⟩, ⟨2076936465639000000000, 0⟩)
  | .score4 => (⟨8868963027356183961648, 0⟩, ⟨8868972251861583682200, 0⟩)
  | .residual1 => (⟨692311435147920000000, 0⟩, ⟨692312155213000000000, 0⟩)
  | .residual2 => (⟨1010993564631103535280, 0⟩, ⟨1010994616153763767000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨197803267185120000000, 0⟩, ⟨197803472918000000000, 0⟩)

def priceD7Chunk181_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk200 compactSamplesD7Chunk200_checked ⟨0, by decide⟩]

theorem priceD7Chunk181_ledger : (compactLinkedCheck geometryD7Chunk181 priceD7Chunk181_scores priceD7Chunk181 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk181) 9330821018910720000000000000000 11024091779135400) = true := by decide +kernel

theorem priceD7Chunk181_checked : compactChargeCheck geometryD7Chunk181 priceD7Chunk181 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk181_ledger).1

theorem priceD7Chunk181_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk181) 9330821018910720000000000000000 11024091779135400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk181_ledger).2

def priceD7Chunk182 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨821612172683610000000, 0⟩, ⟨821613062965530000000, 0⟩)
  | .score2 => (⟨0, 464750134668539937990⟩, ⟨0, 464749631075473002630⟩)
  | .score3 => (⟨1717916361065730000000, 0⟩, ⟨1717918222564290000000, 0⟩)
  | .score4 => (⟨6735025170385138960074, 0⟩, ⟨6735032468318810456202, 0⟩)
  | .residual1 => (⟨821612172683610000000, 0⟩, ⟨821613062965530000000, 0⟩)
  | .residual2 => (⟨464749631075473002630, 0⟩, ⟨464750134668539937990, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨149384031397020000000, 0⟩, ⟨149384193266460000000, 0⟩)

def priceD7Chunk182_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk201 compactSamplesD7Chunk201_checked ⟨0, by decide⟩]

theorem priceD7Chunk182_ledger : (compactLinkedCheck geometryD7Chunk182 priceD7Chunk182_scores priceD7Chunk182 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk182) 9330821018910720000000000000000 8324643101670000) = true := by decide +kernel

theorem priceD7Chunk182_checked : compactChargeCheck geometryD7Chunk182 priceD7Chunk182 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk182_ledger).1

theorem priceD7Chunk182_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk182) 9330821018910720000000000000000 8324643101670000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk182_ledger).2

def priceD7Chunk183 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨678402879037800000000, 0⟩, ⟨678403546263300000000, 0⟩)
  | .score2 => (⟨0, 100503811983493778860⟩, ⟨0, 100503713135681776760⟩)
  | .score3 => (⟨1130671465063000000000, 0⟩, ⟨1130672577105500000000, 0⟩)
  | .score4 => (⟨4100567714287311355480, 0⟩, ⟨4100571747293992178780, 0⟩)
  | .residual1 => (⟨678402879037800000000, 0⟩, ⟨678403546263300000000, 0⟩)
  | .residual2 => (⟨100503713135681776760, 0⟩, ⟨100503811983493778860, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨90453717205040000000, 0⟩, ⟨90453806168440000000, 0⟩)

def priceD7Chunk183_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk202 compactSamplesD7Chunk202_checked ⟨0, by decide⟩]

theorem priceD7Chunk183_ledger : (compactLinkedCheck geometryD7Chunk183 priceD7Chunk183_scores priceD7Chunk183 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk183) 9330821018910720000000000000000 5040045274856760) = true := by decide +kernel

theorem priceD7Chunk183_checked : compactChargeCheck geometryD7Chunk183 priceD7Chunk183 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk183_ledger).1

theorem priceD7Chunk183_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk183) 9330821018910720000000000000000 5040045274856760 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk183_ledger).2

end Goldbach.DS6.Finite
