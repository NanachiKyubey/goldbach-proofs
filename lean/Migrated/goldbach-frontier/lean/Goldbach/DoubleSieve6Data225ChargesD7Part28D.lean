import Goldbach.DoubleSieve6Data225GeometryD7Part28D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part79

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk139 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨27099841410160000000, 0⟩, ⟨27099843062240000000, 0⟩)
  | .score2 => (⟨0, 54199654282164401868⟩, ⟨0, 54199650978006343062⟩)
  | .score3 => (⟨88074484583020000000, 0⟩, ⟨88074489952280000000, 0⟩)
  | .score4 => (⟨301741083266221197346, 0⟩, ⟨301741101661177879844, 0⟩)
  | .residual1 => (⟨27099841410160000000, 0⟩, ⟨27099843062240000000, 0⟩)
  | .residual2 => (⟨54199650978006343062, 0⟩, ⟨54199654282164401868, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨6774960352540000000, 0⟩, ⟨6774960765560000000, 0⟩)

def priceD7Chunk139_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk157 compactSamplesD7Chunk157_checked ⟨0, by decide⟩]

theorem priceD7Chunk139_ledger : (compactLinkedCheck geometryD7Chunk139 priceD7Chunk139_scores priceD7Chunk139 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk139) 9330821018910720000000000000000 378751925813940) = true := by decide +kernel

theorem priceD7Chunk139_checked : compactChargeCheck geometryD7Chunk139 priceD7Chunk139 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk139_ledger).1

theorem priceD7Chunk139_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk139) 9330821018910720000000000000000 378751925813940 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk139_ledger).2

end Goldbach.DS6.Finite
