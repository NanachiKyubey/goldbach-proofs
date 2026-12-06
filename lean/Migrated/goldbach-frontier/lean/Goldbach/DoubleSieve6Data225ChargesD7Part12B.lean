import Goldbach.DoubleSieve6Data225GeometryD7Part12B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part33

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk057 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨67111189787760000000, 0⟩, ⟨67111198669280000000, 0⟩)
  | .score2 => (⟨0, 193876711334599459660⟩, ⟨0, 193876685676886240470⟩)
  | .score3 => (⟨302000354044920000000, 0⟩, ⟨302000394011760000000, 0⟩)
  | .score4 => (⟨879902095904752566042, 0⟩, ⟨879902212351325597076, 0⟩)
  | .residual1 => (⟨67111189787760000000, 0⟩, ⟨67111198669280000000, 0⟩)
  | .residual2 => (⟨193876685676886240470, 0⟩, ⟨193876711334599459660, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨16777797446940000000, 0⟩, ⟨16777799667320000000, 0⟩)

def priceD7Chunk057_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk065 compactSamplesD7Chunk065_checked ⟨0, by decide⟩]

theorem priceD7Chunk057_ledger : (compactLinkedCheck geometryD7Chunk057 priceD7Chunk057_scores priceD7Chunk057 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk057) 9330821018910720000000000000000 939246133140000) = true := by decide +kernel

theorem priceD7Chunk057_checked : compactChargeCheck geometryD7Chunk057 priceD7Chunk057 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk057_ledger).1

theorem priceD7Chunk057_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk057) 9330821018910720000000000000000 939246133140000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk057_ledger).2

end Goldbach.DS6.Finite
