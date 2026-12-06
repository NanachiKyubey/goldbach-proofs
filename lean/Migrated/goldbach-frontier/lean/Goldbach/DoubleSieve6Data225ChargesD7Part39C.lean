import Goldbach.DoubleSieve6Data225GeometryD7Part39C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part106

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk193 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 677312522054220000000⟩, ⟨0, 677312433737800000000⟩)
  | .score2 => (⟨0, 4816441478111157194430⟩, ⟨0, 4816440850083688875700⟩)
  | .score3 => (⟨4741187036164600000000, 0⟩, ⟨4741187654379540000000, 0⟩)
  | .score4 => (⟨30200871791210152944380, 0⟩, ⟨30200875729175476804362, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4816440850083688875700, 0⟩, ⟨4816441478111157194430, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨677312433737800000000, 0⟩, ⟨677312522054220000000, 0⟩)

def priceD7Chunk193_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk212 compactSamplesD7Chunk212_checked ⟨0, by decide⟩]

theorem priceD7Chunk193_ledger : (compactLinkedCheck geometryD7Chunk193 priceD7Chunk193_scores priceD7Chunk193 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk193) 9330821018910720000000000000000 37565984415241800) = true := by decide +kernel

theorem priceD7Chunk193_checked : compactChargeCheck geometryD7Chunk193 priceD7Chunk193 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk193_ledger).1

theorem priceD7Chunk193_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk193) 9330821018910720000000000000000 37565984415241800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk193_ledger).2

end Goldbach.DS6.Finite
