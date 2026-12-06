import Goldbach.DoubleSieve6Data225GeometryD6Part19B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part40

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk095 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 744632992743076000000000⟩, ⟨0, 744632492980446560000000⟩)
  | .score2 => (⟨0, 579158843360702249320700⟩, ⟨0, 579158454656536247853892⟩)
  | .score3 => (⟨372316246490223280000000, 0⟩, ⟨372316496371538000000000, 0⟩)
  | .score4 => (⟨579158361577474625298072, 0⟩, ⟨579158750281578156436200, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨579158454656536247853892, 0⟩, ⟨579158843360702249320700, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨93079061622555820, 0⟩, ⟨93079124092884500, 0⟩)
  | .rough => (⟨93079061622555820000000, 0⟩, ⟨93079124092884500000000, 0⟩)

def priceD6Chunk095_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk079 compactSamplesD6Chunk079_checked ⟨0, by decide⟩]

theorem priceD6Chunk095_ledger : (compactLinkedCheck geometryD6Chunk095 priceD6Chunk095_scores priceD6Chunk095 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk095) 146932807680000000000000 1368746164800) = true := by decide +kernel

theorem priceD6Chunk095_checked : compactChargeCheck geometryD6Chunk095 priceD6Chunk095 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk095_ledger).1

theorem priceD6Chunk095_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk095) 146932807680000000000000 1368746164800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk095_ledger).2

end Goldbach.DS6.Finite
