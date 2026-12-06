import Goldbach.DoubleSieve6Data225GeometryD7Part34C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part94

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk168 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 531058268251890000000⟩, ⟨0, 531058225888350000000⟩)
  | .score2 => (⟨0, 1547280336168021914730⟩, ⟨0, 1547280212738491990950⟩)
  | .score3 => (⟨767084104060950000000, 0⟩, ⟨767084165252730000000, 0⟩)
  | .score4 => (⟨5174304421810931623110, 0⟩, ⟨5174304834575185446474, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1547280212738491990950, 0⟩, ⟨1547280336168021914730, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨118012939086300000000, 0⟩, ⟨118012948500420000000, 0⟩)

def priceD7Chunk168_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk187 compactSamplesD7Chunk187_checked ⟨0, by decide⟩]

theorem priceD7Chunk168_ledger : (compactLinkedCheck geometryD7Chunk168 priceD7Chunk168_scores priceD7Chunk168 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk168) 9330821018910720000000000000000 6592793144617260) = true := by decide +kernel

theorem priceD7Chunk168_checked : compactChargeCheck geometryD7Chunk168 priceD7Chunk168 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk168_ledger).1

theorem priceD7Chunk168_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk168) 9330821018910720000000000000000 6592793144617260 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk168_ledger).2

end Goldbach.DS6.Finite
