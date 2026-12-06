import Goldbach.DoubleSieve6Data225GeometryD7Part08C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part23

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk038 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨193209866236360000000, 0⟩, ⟨193210001610600000000, 0⟩)
  | .score2 => (⟨0, 1309533966968784817650⟩, ⟨0, 1309533049432611458090⟩)
  | .score3 => (⟨1593981396449970000000, 0⟩, ⟨1593982513287450000000, 0⟩)
  | .score4 => (⟨5044923307203910325978, 0⟩, ⟨5044926841975047404130, 0⟩)
  | .residual1 => (⟨193209866236360000000, 0⟩, ⟨193210001610600000000, 0⟩)
  | .residual2 => (⟨1309533049432611458090, 0⟩, ⟨1309533966968784817650, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨96604933118180000000, 0⟩, ⟨96605000805300000000, 0⟩)

def priceD7Chunk038_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk046 compactSamplesD7Chunk046_checked ⟨0, by decide⟩]

theorem priceD7Chunk038_ledger : (compactLinkedCheck geometryD7Chunk038 priceD7Chunk038_scores priceD7Chunk038 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk038) 9330821018910720000000000000000 5407432682677200) = true := by decide +kernel

theorem priceD7Chunk038_checked : compactChargeCheck geometryD7Chunk038 priceD7Chunk038 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk038_ledger).1

theorem priceD7Chunk038_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk038) 9330821018910720000000000000000 5407432682677200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk038_ledger).2

end Goldbach.DS6.Finite
