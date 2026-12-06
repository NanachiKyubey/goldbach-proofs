import Goldbach.DoubleSieve6Data225GeometryD6Part42B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part86

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk210 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 84717327798793800000000⟩, ⟨0, 84717316442858800000000⟩)
  | .score2 => (⟨0, 41417347643719274401812⟩, ⟨0, 41417342091930520729912⟩)
  | .score3 => (⟨9883686353551417047608, 0⟩, ⟨9883687678410424674708, 0⟩)
  | .score4 => (⟨43299948088560181983860, 0⟩, ⟨43299953892702907972110, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨41417342091930520729912, 0⟩, ⟨41417347643719274401812, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨8471731644285880000000, 0⟩, ⟨8471732779879380000000, 0⟩)

def priceD6Chunk210_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk172 compactSamplesD6Chunk172_checked ⟨0, by decide⟩]

theorem priceD6Chunk210_ledger : (compactLinkedCheck geometryD6Chunk210 priceD6Chunk210_scores priceD6Chunk210 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk210) 146932807680000000000000 129913308000) = true := by decide +kernel

theorem priceD6Chunk210_checked : compactChargeCheck geometryD6Chunk210 priceD6Chunk210 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk210_ledger).1

theorem priceD6Chunk210_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk210) 146932807680000000000000 129913308000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk210_ledger).2

end Goldbach.DS6.Finite
