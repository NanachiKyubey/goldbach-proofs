import Goldbach.DoubleSieve6Data225GeometryD7Part44B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part124
import Goldbach.DoubleSieve6Data225SamplesD7Part125

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk219 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 400699921951020000000⟩, ⟨0, 400699822697580000000⟩)
  | .score2 => (⟨0, 979488105957053116826⟩, ⟨0, 979487863337679791354⟩)
  | .score3 => (⟨1024010635743825405690, 0⟩, ⟨1024010889391499891610, 0⟩)
  | .score4 => (⟨4849209055816083226898, 0⟩, ⟨4849210256966302931762, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨979487863337679791354, 0⟩, ⟨979488105957053116826, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨133566607565860000000, 0⟩, ⟨133566640650340000000, 0⟩)

def priceD7Chunk219_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk247 compactSamplesD7Chunk247_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk248 compactSamplesD7Chunk248_checked ⟨0, by decide⟩]

theorem priceD7Chunk219_ledger : (compactLinkedCheck geometryD7Chunk219 priceD7Chunk219_scores priceD7Chunk219 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk219) 9330821018910720000000000000000 7354654751398500) = true := by decide +kernel

theorem priceD7Chunk219_checked : compactChargeCheck geometryD7Chunk219 priceD7Chunk219 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk219_ledger).1

theorem priceD7Chunk219_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk219) 9330821018910720000000000000000 7354654751398500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk219_ledger).2

def priceD7Chunk220 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 143624274841460000000⟩, ⟨0, 143624232584700000000⟩)
  | .score2 => (⟨0, 214296447926795138078⟩, ⟨0, 214296384877052475210⟩)
  | .score3 => (⟨116267232482275414650, 0⟩, ⟨116267266690127741870, 0⟩)
  | .score4 => (⟨734730642698675914170, 0⟩, ⟨734730858869275223406, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨214296384877052475210, 0⟩, ⟨214296447926795138078, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨20517747512100000000, 0⟩, ⟨20517753548780000000, 0⟩)

def priceD7Chunk220_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk249 compactSamplesD7Chunk249_checked ⟨0, by decide⟩]

theorem priceD7Chunk220_ledger : (compactLinkedCheck geometryD7Chunk220 priceD7Chunk220_scores priceD7Chunk220 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk220) 9330821018910720000000000000000 1131485346369000) = true := by decide +kernel

theorem priceD7Chunk220_checked : compactChargeCheck geometryD7Chunk220 priceD7Chunk220 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk220_ledger).1

theorem priceD7Chunk220_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk220) 9330821018910720000000000000000 1131485346369000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk220_ledger).2

end Goldbach.DS6.Finite
