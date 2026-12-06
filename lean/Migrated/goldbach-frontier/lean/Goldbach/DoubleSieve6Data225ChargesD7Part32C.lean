import Goldbach.DoubleSieve6Data225GeometryD7Part32C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part89

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk158 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 287833141422320000000⟩, ⟨0, 287833132467660000000⟩)
  | .score2 => (⟨0, 669150346809575230320⟩, ⟨0, 669150325991910471660⟩)
  | .score3 => (⟨243551112088020000000, 0⟩, ⟨243551119665040000000, 0⟩)
  | .score4 => (⟨1930572714415324284996, 0⟩, ⟨1930572774476590042192, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨669150325991910471660, 0⟩, ⟨669150346809575230320, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨44282020379640000000, 0⟩, ⟨44282021757280000000, 0⟩)

def priceD7Chunk158_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk177 compactSamplesD7Chunk177_checked ⟨0, by decide⟩]

theorem priceD7Chunk158_ledger : (compactLinkedCheck geometryD7Chunk158 priceD7Chunk158_scores priceD7Chunk158 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk158) 9330821018910720000000000000000 2474530860566520) = true := by decide +kernel

theorem priceD7Chunk158_checked : compactChargeCheck geometryD7Chunk158 priceD7Chunk158 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk158_ledger).1

theorem priceD7Chunk158_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk158) 9330821018910720000000000000000 2474530860566520 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk158_ledger).2

end Goldbach.DS6.Finite
