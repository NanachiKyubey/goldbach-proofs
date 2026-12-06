import Goldbach.DoubleSieve6Data225GeometryD7Part02B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part08

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk010 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 346459523490880000000⟩, ⟨0, 346459477593200000000⟩)
  | .score2 => (⟨0, 3041143830425040064720⟩, ⟨0, 3041143427545520528300⟩)
  | .score3 => (⟨2338601473754100000000, 0⟩, ⟨2338601783563440000000, 0⟩)
  | .score4 => (⟨8969449174142032349820, 0⟩, ⟨8969450362381738854288, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3041143427545520528300, 0⟩, ⟨3041143830425040064720, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨173229738796600000000, 0⟩, ⟨173229761745440000000, 0⟩)

def priceD7Chunk010_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk015 compactSamplesD7Chunk015_checked ⟨0, by decide⟩]

theorem priceD7Chunk010_ledger : (compactLinkedCheck geometryD7Chunk010 priceD7Chunk010_scores priceD7Chunk010 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk010) 9330821018910720000000000000000 9717667781371200) = true := by decide +kernel

theorem priceD7Chunk010_checked : compactChargeCheck geometryD7Chunk010 priceD7Chunk010 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk010_ledger).1

theorem priceD7Chunk010_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk010) 9330821018910720000000000000000 9717667781371200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk010_ledger).2

end Goldbach.DS6.Finite
