import Goldbach.DoubleSieve6Data225GeometryD7Part06C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part18

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk028 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 1497400218581570798040⟩, ⟨0, 1497400025711100147630⟩)
  | .score3 => (⟨1443921922638900000000, 0⟩, ⟨1443922108621200000000, 0⟩)
  | .score4 => (⟨5005595026240758756474, 0⟩, ⟨5005595670979273528392, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1497400025711100147630, 0⟩, ⟨1497400218581570798040, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨96261461509260000000, 0⟩, ⟨96261473908080000000, 0⟩)

def priceD7Chunk028_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk036 compactSamplesD7Chunk036_checked ⟨0, by decide⟩]

theorem priceD7Chunk028_ledger : (compactLinkedCheck geometryD7Chunk028 priceD7Chunk028_scores priceD7Chunk028 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk028) 9330821018910720000000000000000 5409595301733000) = true := by decide +kernel

theorem priceD7Chunk028_checked : compactChargeCheck geometryD7Chunk028 priceD7Chunk028 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk028_ledger).1

theorem priceD7Chunk028_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk028) 9330821018910720000000000000000 5409595301733000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk028_ledger).2

end Goldbach.DS6.Finite
