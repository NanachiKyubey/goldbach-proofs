import Goldbach.DoubleSieve6Data225GeometryD6Part40B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part83

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk197 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 8284559457054589380000000⟩, ⟨0, 8284554241756346340000000⟩)
  | .score2 => (⟨0, 4295696146174171862215064⟩, ⟨0, 4295693441946303149336152⟩)
  | .score3 => (⟨613670623207475715878916, 0⟩, ⟨613671009525825457373412, 0⟩)
  | .score4 => (⟨4500250224298192368447498, 0⟩, ⟨4500253057298786380732986, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4295693441946303149336152, 0⟩, ⟨4295696146174171862215064, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨920506026861816260000000, 0⟩, ⟨920506606339398820000000, 0⟩)

def priceD6Chunk197_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk165 compactSamplesD6Chunk165_checked ⟨0, by decide⟩]

theorem priceD6Chunk197_ledger : (compactLinkedCheck geometryD6Chunk197 priceD6Chunk197_scores priceD6Chunk197 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk197) 146932807680000000000000 13188487653810) = true := by decide +kernel

theorem priceD6Chunk197_checked : compactChargeCheck geometryD6Chunk197 priceD6Chunk197 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk197_ledger).1

theorem priceD6Chunk197_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk197) 146932807680000000000000 13188487653810 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk197_ledger).2

end Goldbach.DS6.Finite
