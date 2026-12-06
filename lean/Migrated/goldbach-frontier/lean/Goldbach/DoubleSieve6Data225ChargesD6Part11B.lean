import Goldbach.DoubleSieve6Data225GeometryD6Part11B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part25

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk055 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 516936046530893220000000⟩, ⟨0, 516935563257405160000000⟩)
  | .score2 => (⟨0, 584816385019469514524424⟩, ⟨0, 584815838285968998017872⟩)
  | .score3 => (⟨610923847486024280000000, 0⟩, ⟨610924418627419260000000, 0⟩)
  | .score4 => (⟨584815744297684769398752, 0⟩, ⟨584816291031097417998384, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨584815838285968998017872, 0⟩, ⟨584816385019469514524424, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨93988284228619120, 0⟩, ⟨93988372096526040, 0⟩)
  | .rough => (⟨93988284228619120000000, 0⟩, ⟨93988372096526040000000, 0⟩)

def priceD6Chunk055_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk050 compactSamplesD6Chunk050_checked ⟨1, by decide⟩]

theorem priceD6Chunk055_ledger : (compactLinkedCheck geometryD6Chunk055 priceD6Chunk055_scores priceD6Chunk055 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk055) 146932807680000000000000 1331748734400) = true := by decide +kernel

theorem priceD6Chunk055_checked : compactChargeCheck geometryD6Chunk055 priceD6Chunk055 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk055_ledger).1

theorem priceD6Chunk055_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk055) 146932807680000000000000 1331748734400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk055_ledger).2

end Goldbach.DS6.Finite
