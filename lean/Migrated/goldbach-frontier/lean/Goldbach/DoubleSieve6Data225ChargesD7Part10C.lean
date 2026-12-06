import Goldbach.DoubleSieve6Data225GeometryD7Part10C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part28

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk048 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨31443288450160000000, 0⟩, ⟨31443289848440000000, 0⟩)
  | .score2 => (⟨0, 213115551713332883110⟩, ⟨0, 213115542236105306540⟩)
  | .score3 => (⟨259407129713820000000, 0⟩, ⟨259407141249630000000, 0⟩)
  | .score4 => (⟨821019039282867899468, 0⟩, ⟨821019075793505267062, 0⟩)
  | .residual1 => (⟨31443288450160000000, 0⟩, ⟨31443289848440000000, 0⟩)
  | .residual2 => (⟨213115542236105306540, 0⟩, ⟨213115551713332883110, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨15721644225080000000, 0⟩, ⟨15721644924220000000, 0⟩)

def priceD7Chunk048_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk056 compactSamplesD7Chunk056_checked ⟨0, by decide⟩]

theorem priceD7Chunk048_ledger : (compactLinkedCheck geometryD7Chunk048 priceD7Chunk048_scores priceD7Chunk048 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk048) 9330821018910720000000000000000 883734110784000) = true := by decide +kernel

theorem priceD7Chunk048_checked : compactChargeCheck geometryD7Chunk048 priceD7Chunk048 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk048_ledger).1

theorem priceD7Chunk048_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk048) 9330821018910720000000000000000 883734110784000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk048_ledger).2

end Goldbach.DS6.Finite
