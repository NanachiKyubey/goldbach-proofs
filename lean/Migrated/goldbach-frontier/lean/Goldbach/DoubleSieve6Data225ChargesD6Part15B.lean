import Goldbach.DoubleSieve6Data225GeometryD6Part15B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part31

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk072 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2836489904844716280000000⟩, ⟨0, 2836488832075820640000000⟩)
  | .score2 => (⟨0, 2836489148447408321408992⟩, ⟨0, 2836488075678798753114496⟩)
  | .score3 => (⟨2127366624056865480000000, 0⟩, ⟨2127367428633537210000000, 0⟩)
  | .score4 => (⟨3046597865777099883619792, 0⟩, ⟨3046599018009885350662084, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2836488075678798753114496, 0⟩, ⟨2836489148447408321408992, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨472748138679303440000000, 0⟩, ⟨472748317474119380000000, 0⟩)

def priceD6Chunk072_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk062 compactSamplesD6Chunk062_checked ⟨0, by decide⟩]

theorem priceD6Chunk072_ledger : (compactLinkedCheck geometryD6Chunk072 priceD6Chunk072_scores priceD6Chunk072 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk072) 146932807680000000000000 6719052299700) = true := by decide +kernel

theorem priceD6Chunk072_checked : compactChargeCheck geometryD6Chunk072 priceD6Chunk072 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk072_ledger).1

theorem priceD6Chunk072_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk072) 146932807680000000000000 6719052299700 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk072_ledger).2

end Goldbach.DS6.Finite
