import Goldbach.DoubleSieve6Data225GeometryD6Part26B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part57

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk130 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 282368886104887680000000⟩, ⟨0, 282368851043266920000000⟩)
  | .score2 => (⟨0, 460156572555703022552000⟩, ⟨0, 460156515418263201450500⟩)
  | .score3 => (⟨282368851043266920000000, 0⟩, ⟨282368886104887680000000, 0⟩)
  | .score4 => (⟨704166367504675301067004, 0⟩, ⟨704166454940715211902016, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨460156515418263201450500, 0⟩, ⟨460156572555703022552000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨94122950347755640000000, 0⟩, ⟨94122962034962560000000, 0⟩)

def priceD6Chunk130_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk114 compactSamplesD6Chunk114_checked ⟨0, by decide⟩]

theorem priceD6Chunk130_ledger : (compactLinkedCheck geometryD6Chunk130 priceD6Chunk130_scores priceD6Chunk130 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk130) 146932807680000000000000 1237647491460) = true := by decide +kernel

theorem priceD6Chunk130_checked : compactChargeCheck geometryD6Chunk130 priceD6Chunk130 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk130_ledger).1

theorem priceD6Chunk130_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk130) 146932807680000000000000 1237647491460 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk130_ledger).2

end Goldbach.DS6.Finite
