import Goldbach.DoubleSieve6Data225GeometryD6Part03B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part10

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk015 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 178590626276629593645068⟩, ⟨0, 178590533496992324850456⟩)
  | .score3 => (⟨215265431320040700000000, 0⟩, ⟨215265543152668350000000, 0⟩)
  | .score4 => (⟨315722520664702073578836, 0⟩, ⟨315722684685831140612458, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨178590533496992324850456, 0⟩, ⟨178590626276629593645068, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨28702057509338760000000, 0⟩, ⟨28702072420355780000000, 0⟩)

def priceD6Chunk015_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk019 compactSamplesD6Chunk019_checked ⟨0, by decide⟩]

theorem priceD6Chunk015_ledger : (compactLinkedCheck geometryD6Chunk015 priceD6Chunk015_scores priceD6Chunk015 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk015) 146932807680000000000000 369035338050) = true := by decide +kernel

theorem priceD6Chunk015_checked : compactChargeCheck geometryD6Chunk015 priceD6Chunk015 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk015_ledger).1

theorem priceD6Chunk015_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk015) 146932807680000000000000 369035338050 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk015_ledger).2

end Goldbach.DS6.Finite
