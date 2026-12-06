import Goldbach.DoubleSieve6Data225GeometryD7Part07D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part22

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk035 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 341958819240000000000⟩, ⟨0, 341958782176560000000⟩)
  | .score2 => (⟨0, 1671798239642047905000⟩, ⟨0, 1671798058443054749070⟩)
  | .score3 => (⟨1025876346529680000000, 0⟩, ⟨1025876457720000000000, 0⟩)
  | .score4 => (⟨4407467888407057028370, 0⟩, ⟨4407468366113523855000, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1671798058443054749070, 0⟩, ⟨1671798239642047905000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨85489695544140000000, 0⟩, ⟨85489704810000000000, 0⟩)

def priceD7Chunk035_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk043 compactSamplesD7Chunk043_checked ⟨0, by decide⟩]

theorem priceD7Chunk035_ledger : (compactLinkedCheck geometryD7Chunk035 priceD7Chunk035_scores priceD7Chunk035 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk035) 9330821018910720000000000000000 4807958260555800) = true := by decide +kernel

theorem priceD7Chunk035_checked : compactChargeCheck geometryD7Chunk035 priceD7Chunk035 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk035_ledger).1

theorem priceD7Chunk035_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk035) 9330821018910720000000000000000 4807958260555800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk035_ledger).2

end Goldbach.DS6.Finite
