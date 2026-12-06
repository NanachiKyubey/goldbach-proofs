import Goldbach.DoubleSieve6Data225GeometryD6Part37C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part79

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk183 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 6917394687846816000000000⟩, ⟨0, 6917392402045558720000000⟩)
  | .score2 => (⟨0, 4035145633054949894750400⟩, ⟨0, 4035144299671302211647568⟩)
  | .score3 => (⟨864674050255694840000000, 0⟩, ⟨864674335980852000000000, 0⟩)
  | .score4 => (⟨4611593522396090395698428, 0⟩, ⟨4611595046263128564608400, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4035144299671302211647568, 0⟩, ⟨4035145633054949894750400, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨864674050255694840000000, 0⟩, ⟨864674335980852000000000, 0⟩)

def priceD6Chunk183_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk158 compactSamplesD6Chunk158_checked ⟨0, by decide⟩]

theorem priceD6Chunk183_ledger : (compactLinkedCheck geometryD6Chunk183 priceD6Chunk183_scores priceD6Chunk183 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk183) 146932807680000000000000 12362700883860) = true := by decide +kernel

theorem priceD6Chunk183_checked : compactChargeCheck geometryD6Chunk183 priceD6Chunk183 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk183_ledger).1

theorem priceD6Chunk183_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk183) 146932807680000000000000 12362700883860 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk183_ledger).2

end Goldbach.DS6.Finite
