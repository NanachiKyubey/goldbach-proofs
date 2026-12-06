import Goldbach.DoubleSieve6Data225GeometryD7Part09E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part27

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk045 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨219349229121160000000, 0⟩, ⟨219349522811680000000, 0⟩)
  | .score2 => (⟨0, 1486701766812315114920⟩, ⟨0, 1486699776243977499290⟩)
  | .score3 => (⟨1809631140249570000000, 0⟩, ⟨1809633563196360000000, 0⟩)
  | .score4 => (⟨5727450983568357059018, 0⟩, ⟨5727458652152670658664, 0⟩)
  | .residual1 => (⟨219349229121160000000, 0⟩, ⟨219349522811680000000, 0⟩)
  | .residual2 => (⟨1486699776243977499290, 0⟩, ⟨1486701766812315114920, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨109674614560580000000, 0⟩, ⟨109674761405840000000, 0⟩)

def priceD7Chunk045_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk053 compactSamplesD7Chunk053_checked ⟨0, by decide⟩]

theorem priceD7Chunk045_ledger : (compactLinkedCheck geometryD7Chunk045 priceD7Chunk045_scores priceD7Chunk045 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk045) 9330821018910720000000000000000 6143841077290560) = true := by decide +kernel

theorem priceD7Chunk045_checked : compactChargeCheck geometryD7Chunk045 priceD7Chunk045 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk045_ledger).1

theorem priceD7Chunk045_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk045) 9330821018910720000000000000000 6143841077290560 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk045_ledger).2

end Goldbach.DS6.Finite
