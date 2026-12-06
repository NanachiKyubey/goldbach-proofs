import Goldbach.DoubleSieve6Data225GeometryD7Part41B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part111

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk202 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2195668987193520000000⟩, ⟨0, 2195668582915350000000⟩)
  | .score2 => (⟨0, 8132100545270032340112⟩, ⟨0, 8132099047944731544210⟩)
  | .score3 => (⟨8782674331661400000000, 0⟩, ⟨8782675948774080000000, 0⟩)
  | .score4 => (⟨65594134110895465656170, 0⟩, ⟨65594146188436086963024, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨8132099047944731544210, 0⟩, ⟨8132100545270032340112, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1463779055276900000000, 0⟩, ⟨1463779324795680000000, 0⟩)

def priceD7Chunk202_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk221 compactSamplesD7Chunk221_checked ⟨0, by decide⟩]

theorem priceD7Chunk202_ledger : (compactLinkedCheck geometryD7Chunk202 priceD7Chunk202_scores priceD7Chunk202 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk202) 9330821018910720000000000000000 80799986587831000) = true := by decide +kernel

theorem priceD7Chunk202_checked : compactChargeCheck geometryD7Chunk202 priceD7Chunk202 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk202_ledger).1

theorem priceD7Chunk202_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk202) 9330821018910720000000000000000 80799986587831000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk202_ledger).2

end Goldbach.DS6.Finite
