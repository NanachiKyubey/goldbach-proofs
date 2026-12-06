import Goldbach.DoubleSieve6Data225GeometryD7Part05B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part15

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk022 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 354719891872160000000⟩, ⟨0, 354719793470640000000⟩)
  | .score2 => (⟨0, 1734185689715141106020⟩, ⟨0, 1734185208641167696830⟩)
  | .score3 => (⟨1064159380411920000000, 0⟩, ⟨1064159675616480000000, 0⟩)
  | .score4 => (⟨4571943113006545858530, 0⟩, ⟨4571944381292556265820, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1734185208641167696830, 0⟩, ⟨1734185689715141106020, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨88679948367660000000, 0⟩, ⟨88679972968040000000, 0⟩)

def priceD7Chunk022_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk030 compactSamplesD7Chunk030_checked ⟨0, by decide⟩]

theorem priceD7Chunk022_ledger : (compactLinkedCheck geometryD7Chunk022 priceD7Chunk022_scores priceD7Chunk022 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk022) 9330821018910720000000000000000 4989698331628500) = true := by decide +kernel

theorem priceD7Chunk022_checked : compactChargeCheck geometryD7Chunk022 priceD7Chunk022 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk022_ledger).1

theorem priceD7Chunk022_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk022) 9330821018910720000000000000000 4989698331628500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk022_ledger).2

end Goldbach.DS6.Finite
