import Goldbach.DoubleSieve6Data225GeometryD6Part06B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part16

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk030 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 67187404138523340000000⟩, ⟨0, 67187361417962730000000⟩)
  | .score2 => (⟨0, 278703233394163453152536⟩, ⟨0, 278703056182995272425492⟩)
  | .score3 => (⟨403124168507776380000000, 0⟩, ⟨403124424831140040000000, 0⟩)
  | .score4 => (⟨442938722531289486306518, 0⟩, ⟨442939004170427310149044, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨278703056182995272425492, 0⟩, ⟨278703233394163453152536, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨44791574278641820000000, 0⟩, ⟨44791602759015560000000, 0⟩)

def priceD6Chunk030_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk031 compactSamplesD6Chunk031_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk032 compactSamplesD6Chunk032_checked ⟨0, by decide⟩]

theorem priceD6Chunk030_ledger : (compactLinkedCheck geometryD6Chunk030 priceD6Chunk030_scores priceD6Chunk030 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk030) 146932807680000000000000 591704870400) = true := by decide +kernel

theorem priceD6Chunk030_checked : compactChargeCheck geometryD6Chunk030 priceD6Chunk030 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk030_ledger).1

theorem priceD6Chunk030_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk030) 146932807680000000000000 591704870400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk030_ledger).2

end Goldbach.DS6.Finite
