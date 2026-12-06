import Goldbach.DoubleSieve6Data225GeometryD7Part21B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part56

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk102 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨111106657427620000000, 0⟩, ⟨111106693784900000000, 0⟩)
  | .score2 => (⟨0, 1061685623349648087450⟩, ⟨0, 1061685275935823004810⟩)
  | .score3 => (⟨1611046532700490000000, 0⟩, ⟨1611047059881050000000, 0⟩)
  | .score4 => (⟨5851616161603636152530, 0⟩, ⟨5851618076420013186850, 0⟩)
  | .residual1 => (⟨111106657427620000000, 0⟩, ⟨111106693784900000000, 0⟩)
  | .residual2 => (⟨1061685275935823004810, 0⟩, ⟨1061685623349648087450, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨111106657427620000000, 0⟩, ⟨111106693784900000000, 0⟩)

def priceD7Chunk102_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk112 compactSamplesD7Chunk112_checked ⟨0, by decide⟩]

theorem priceD7Chunk102_ledger : (compactLinkedCheck geometryD7Chunk102 priceD7Chunk102_scores priceD7Chunk102 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk102) 9330821018910720000000000000000 6187120928478000) = true := by decide +kernel

theorem priceD7Chunk102_checked : compactChargeCheck geometryD7Chunk102 priceD7Chunk102 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk102_ledger).1

theorem priceD7Chunk102_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk102) 9330821018910720000000000000000 6187120928478000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk102_ledger).2

end Goldbach.DS6.Finite
