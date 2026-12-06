import Goldbach.DoubleSieve6Data225GeometryD6Part09B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part23

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk045 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 148795406392459120000000⟩, ⟨0, 148795290119443520000000⟩)
  | .score2 => (⟨0, 206660228791312958488120⟩, ⟨0, 206660067301058731327520⟩)
  | .score3 => (⟨148795290119443520000000, 0⟩, ⟨148795406392459120000000, 0⟩)
  | .score4 => (⟨271831775713274238438648, 0⟩, ⟨271831988130618044908338, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨206660067301058731327520, 0⟩, ⟨206660228791312958488120, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨37198822529860880000000, 0⟩, ⟨37198851598114780000000, 0⟩)

def priceD6Chunk045_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk045 compactSamplesD6Chunk045_checked ⟨1, by decide⟩]

theorem priceD6Chunk045_ledger : (compactLinkedCheck geometryD6Chunk045 priceD6Chunk045_scores priceD6Chunk045 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk045) 146932807680000000000000 502138828800) = true := by decide +kernel

theorem priceD6Chunk045_checked : compactChargeCheck geometryD6Chunk045 priceD6Chunk045 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk045_ledger).1

theorem priceD6Chunk045_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk045) 146932807680000000000000 502138828800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk045_ledger).2

end Goldbach.DS6.Finite
