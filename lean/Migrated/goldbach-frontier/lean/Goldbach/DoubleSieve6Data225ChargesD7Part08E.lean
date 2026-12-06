import Goldbach.DoubleSieve6Data225GeometryD7Part08E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part24

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk040 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 239685791149680000000⟩, ⟨0, 239685535677680000000⟩)
  | .score2 => (⟨0, 2103908005330330149420⟩, ⟨0, 2103905762854531481420⟩)
  | .score3 => (⟨1617877365824340000000, 0⟩, ⟨1617879090260340000000, 0⟩)
  | .score4 => (⟨6205190993684488557468, 0⟩, ⟨6205197607569423484668, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2103905762854531481420, 0⟩, ⟨2103908005330330149420, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨119842767838840000000, 0⟩, ⟨119842895574840000000, 0⟩)

def priceD7Chunk040_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk048 compactSamplesD7Chunk048_checked ⟨0, by decide⟩]

theorem priceD7Chunk040_ledger : (compactLinkedCheck geometryD7Chunk040 priceD7Chunk040_scores priceD7Chunk040 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk040) 9330821018910720000000000000000 6727696529183280) = true := by decide +kernel

theorem priceD7Chunk040_checked : compactChargeCheck geometryD7Chunk040 priceD7Chunk040 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk040_ledger).1

theorem priceD7Chunk040_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk040) 9330821018910720000000000000000 6727696529183280 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk040_ledger).2

end Goldbach.DS6.Finite
