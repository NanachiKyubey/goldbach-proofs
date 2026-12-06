import Goldbach.DoubleSieve6Data225GeometryD7Part11B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part30

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk052 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 583237826558978097150⟩, ⟨0, 583237603112828494950⟩)
  | .score3 => (⟨562407871498500000000, 0⟩, ⟨562408086964500000000, 0⟩)
  | .score4 => (⟨1949680242506833191010, 0⟩, ⟨1949680989455488110570, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨583237603112828494950, 0⟩, ⟨583237826558978097150, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨37493858099900000000, 0⟩, ⟨37493872464300000000, 0⟩)

def priceD7Chunk052_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk060 compactSamplesD7Chunk060_checked ⟨0, by decide⟩]

theorem priceD7Chunk052_ledger : (compactLinkedCheck geometryD7Chunk052 priceD7Chunk052_scores priceD7Chunk052 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk052) 9330821018910720000000000000000 2107829994007500) = true := by decide +kernel

theorem priceD7Chunk052_checked : compactChargeCheck geometryD7Chunk052 priceD7Chunk052 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk052_ledger).1

theorem priceD7Chunk052_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk052) 9330821018910720000000000000000 2107829994007500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk052_ledger).2

end Goldbach.DS6.Finite
