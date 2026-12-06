import Goldbach.DoubleSieve6Data225GeometryD7Part21D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part57

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk104 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 264829425790200000000⟩, ⟨0, 264829257777720000000⟩)
  | .score2 => (⟨0, 1687060634682839003400⟩, ⟨0, 1687059564381680823240⟩)
  | .score3 => (⟨2118634062221760000000, 0⟩, ⟨2118635406321600000000, 0⟩)
  | .score4 => (⟨9298447700352755062120, 0⟩, ⟨9298453599456469644200, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1687059564381680823240, 0⟩, ⟨1687060634682839003400, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨176552838518480000000, 0⟩, ⟨176552950526800000000, 0⟩)

def priceD7Chunk104_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk114 compactSamplesD7Chunk114_checked ⟨0, by decide⟩]

theorem priceD7Chunk104_ledger : (compactLinkedCheck geometryD7Chunk104 priceD7Chunk104_scores priceD7Chunk104 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk104) 9330821018910720000000000000000 9804390879024000) = true := by decide +kernel

theorem priceD7Chunk104_checked : compactChargeCheck geometryD7Chunk104 priceD7Chunk104 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk104_ledger).1

theorem priceD7Chunk104_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk104) 9330821018910720000000000000000 9804390879024000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk104_ledger).2

end Goldbach.DS6.Finite
