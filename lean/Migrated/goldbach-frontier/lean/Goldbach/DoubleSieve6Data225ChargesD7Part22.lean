import Goldbach.DoubleSieve6Data225GeometryD7Part22
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part59
import Goldbach.DoubleSieve6Data225SamplesD7Part60
import Goldbach.DoubleSieve6Data225SamplesD7Part61

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk106 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3738634307360000000⟩, ⟨0, 3738630006720000000⟩)
  | .score2 => (⟨0, 12947723424960685006⟩, ⟨0, 12947708696555930094⟩)
  | .score3 => (⟨6543510361920000000, 0⟩, ⟨6543517734840000000, 0⟩)
  | .score4 => (⟨33850966367760520146, 0⟩, ⟨33851004741942474562, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨12947708696555930094, 0⟩, ⟨12947723424960685006, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨778956905580000000, 0⟩, ⟨778957788780000000, 0⟩)

def priceD7Chunk106_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk117 compactSamplesD7Chunk117_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk118 compactSamplesD7Chunk118_checked ⟨0, by decide⟩]

theorem priceD7Chunk106_ledger : (compactLinkedCheck geometryD7Chunk106 priceD7Chunk106_scores priceD7Chunk106 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk106) 9330821018910720000000000000000 43522551366000) = true := by decide +kernel

theorem priceD7Chunk106_checked : compactChargeCheck geometryD7Chunk106 priceD7Chunk106 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk106_ledger).1

theorem priceD7Chunk106_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk106) 9330821018910720000000000000000 43522551366000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk106_ledger).2

def priceD7Chunk107 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1247731928560000000⟩, ⟨0, 1247730682320000000⟩)
  | .score2 => (⟨0, 19068506864225913152⟩, ⟨0, 19068486831495190734⟩)
  | .score3 => (⟨15914097882420000000, 0⟩, ⟨15914114696460000000, 0⟩)
  | .score4 => (⟨61630373139025047146, 0⟩, ⟨61630438064508511048, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨19068486831495190734, 0⟩, ⟨19068506864225913152, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1404157991180000000, 0⟩, ⟨1404159470240000000, 0⟩)

def priceD7Chunk107_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk119 compactSamplesD7Chunk119_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk120 compactSamplesD7Chunk120_checked ⟨0, by decide⟩]

theorem priceD7Chunk107_ledger : (compactLinkedCheck geometryD7Chunk107 priceD7Chunk107_scores priceD7Chunk107 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk107) 9330821018910720000000000000000 78340592458800) = true := by decide +kernel

theorem priceD7Chunk107_checked : compactChargeCheck geometryD7Chunk107 priceD7Chunk107 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk107_ledger).1

theorem priceD7Chunk107_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk107) 9330821018910720000000000000000 78340592458800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk107_ledger).2

def priceD7Chunk108 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 6534606770640000000⟩, ⟨0, 6534604647400000000⟩)
  | .score2 => (⟨0, 22510476592757562660⟩, ⟨0, 22510470508639205448⟩)
  | .score3 => (⟨11204392016210000000, 0⟩, ⟨11204394520080000000, 0⟩)
  | .score4 => (⟨60916603198451123588, 0⟩, ⟨60916618640986597764, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨22510470508639205448, 0⟩, ⟨22510476592757562660, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1400464826240000000, 0⟩, ⟨1400465182440000000, 0⟩)

def priceD7Chunk108_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk121 compactSamplesD7Chunk121_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk122 compactSamplesD7Chunk122_checked ⟨0, by decide⟩]

theorem priceD7Chunk108_ledger : (compactLinkedCheck geometryD7Chunk108 priceD7Chunk108_scores priceD7Chunk108 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk108) 9330821018910720000000000000000 78340592458800) = true := by decide +kernel

theorem priceD7Chunk108_checked : compactChargeCheck geometryD7Chunk108 priceD7Chunk108 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk108_ledger).1

theorem priceD7Chunk108_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk108) 9330821018910720000000000000000 78340592458800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk108_ledger).2

end Goldbach.DS6.Finite
