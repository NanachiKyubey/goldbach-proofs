import Goldbach.DoubleSieve6Data225GeometryD7Part09C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part26

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk043 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 1813581828794736304290⟩, ⟨0, 1813581286200957091770⟩)
  | .score3 => (⟨1748811094343100000000, 0⟩, ⟨1748811617558700000000, 0⟩)
  | .score4 => (⟨6062543949523276475646, 0⟩, ⟨6062545763337004177142, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1813581286200957091770, 0⟩, ⟨1813581828794736304290, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨116587406289540000000, 0⟩, ⟨116587441170580000000, 0⟩)

def priceD7Chunk043_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk051 compactSamplesD7Chunk051_checked ⟨0, by decide⟩]

theorem priceD7Chunk043_ledger : (compactLinkedCheck geometryD7Chunk043 priceD7Chunk043_scores priceD7Chunk043 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk043) 9330821018910720000000000000000 6535177020918000) = true := by decide +kernel

theorem priceD7Chunk043_checked : compactChargeCheck geometryD7Chunk043 priceD7Chunk043 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk043_ledger).1

theorem priceD7Chunk043_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk043) 9330821018910720000000000000000 6535177020918000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk043_ledger).2

end Goldbach.DS6.Finite
