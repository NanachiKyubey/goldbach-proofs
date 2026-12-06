import Goldbach.DoubleSieve6Data225GeometryD7Part01
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part01
import Goldbach.DoubleSieve6Data225SamplesD7Part02
import Goldbach.DoubleSieve6Data225SamplesD7Part03

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk001 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 324636931811960000000⟩, ⟨0, 324636896772440000000⟩)
  | .score2 => (⟨0, 592777011716094597740⟩, ⟨0, 592776947720850675020⟩)
  | .score3 => (⟨15086032011270000000, 0⟩, ⟨15086033653230000000, 0⟩)
  | .score4 => (⟨860283239113546650912, 0⟩, ⟨860283332015128239696, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨592776947720850675020, 0⟩, ⟨592777011716094597740, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨17237580306040000000, 0⟩, ⟨17237582167480000000, 0⟩)

def priceD7Chunk001_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk001 compactSamplesD7Chunk001_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk002 compactSamplesD7Chunk002_checked ⟨0, by decide⟩]

theorem priceD7Chunk001_ledger : (compactLinkedCheck geometryD7Chunk001 priceD7Chunk001_scores priceD7Chunk001 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk001) 9330821018910720000000000000000 975248582246400) = true := by decide +kernel

theorem priceD7Chunk001_checked : compactChargeCheck geometryD7Chunk001 priceD7Chunk001 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk001_ledger).1

theorem priceD7Chunk001_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk001) 9330821018910720000000000000000 975248582246400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk001_ledger).2

def priceD7Chunk002 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 418628192753040000000⟩, ⟨0, 418628141812200000000⟩)
  | .score2 => (⟨0, 856943028058050006630⟩, ⟨0, 856942923435316342140⟩)
  | .score3 => (⟨108689713285050000000, 0⟩, ⟨108689726844120000000, 0⟩)
  | .score4 => (⟨1418709656847231904152, 0⟩, ⟨1418709830638064281930, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨856942923435316342140, 0⟩, ⟨856943028058050006630, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨28177387976280000000, 0⟩, ⟨28177391427260000000, 0⟩)

def priceD7Chunk002_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk003 compactSamplesD7Chunk003_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk004 compactSamplesD7Chunk004_checked ⟨0, by decide⟩]

theorem priceD7Chunk002_ledger : (compactLinkedCheck geometryD7Chunk002 priceD7Chunk002_scores priceD7Chunk002 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk002) 9330821018910720000000000000000 1592906017669120) = true := by decide +kernel

theorem priceD7Chunk002_checked : compactChargeCheck geometryD7Chunk002 priceD7Chunk002 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk002_ledger).1

theorem priceD7Chunk002_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk002) 9330821018910720000000000000000 1592906017669120 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk002_ledger).2

def priceD7Chunk003 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 604705196491760000000⟩, ⟨0, 604705149897800000000⟩)
  | .score2 => (⟨0, 1348322538579645276830⟩, ⟨0, 1348322437560236298440⟩)
  | .score3 => (⟨263530898009850000000, 0⟩, ⟨263530915546080000000, 0⟩)
  | .score4 => (⟨2418617232300711862732, 0⟩, ⟨2418617409060130376098, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1348322437560236298440, 0⟩, ⟨1348322538579645276830, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨47803984028880000000, 0⟩, ⟨47803987527660000000, 0⟩)

def priceD7Chunk003_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk005 compactSamplesD7Chunk005_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk006 compactSamplesD7Chunk006_checked ⟨0, by decide⟩]

theorem priceD7Chunk003_ledger : (compactLinkedCheck geometryD7Chunk003 priceD7Chunk003_scores priceD7Chunk003 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk003) 9330821018910720000000000000000 2698187744215040) = true := by decide +kernel

theorem priceD7Chunk003_checked : compactChargeCheck geometryD7Chunk003 priceD7Chunk003 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk003_ledger).1

theorem priceD7Chunk003_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk003) 9330821018910720000000000000000 2698187744215040 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk003_ledger).2

end Goldbach.DS6.Finite
