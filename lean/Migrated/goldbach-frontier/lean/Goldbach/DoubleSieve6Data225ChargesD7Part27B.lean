import Goldbach.DoubleSieve6Data225GeometryD7Part27B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part75

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk132 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨79049803826880000000, 0⟩, ⟨79049810557960000000, 0⟩)
  | .score2 => (⟨0, 377682244210972090082⟩, ⟨0, 377682212051383314096⟩)
  | .score3 => (⟨454536372004560000000, 0⟩, ⟨454536410708270000000, 0⟩)
  | .score4 => (⟨1751564514090718515888, 0⟩, ⟨1751564663236197678946, 0⟩)
  | .residual1 => (⟨79049803826880000000, 0⟩, ⟨79049810557960000000, 0⟩)
  | .residual2 => (⟨377682212051383314096, 0⟩, ⟨377682244210972090082, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨39524901913440000000, 0⟩, ⟨39524905278980000000, 0⟩)

def priceD7Chunk132_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk150 compactSamplesD7Chunk150_checked ⟨0, by decide⟩]

theorem priceD7Chunk132_ledger : (compactLinkedCheck geometryD7Chunk132 priceD7Chunk132_scores priceD7Chunk132 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk132) 9330821018910720000000000000000 2211671273540400) = true := by decide +kernel

theorem priceD7Chunk132_checked : compactChargeCheck geometryD7Chunk132 priceD7Chunk132 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk132_ledger).1

theorem priceD7Chunk132_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk132) 9330821018910720000000000000000 2211671273540400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk132_ledger).2

end Goldbach.DS6.Finite
