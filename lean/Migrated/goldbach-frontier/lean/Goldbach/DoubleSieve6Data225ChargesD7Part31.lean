import Goldbach.DoubleSieve6Data225GeometryD7Part31
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part85

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk151 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 86178197566740000000⟩, ⟨0, 86178169065900000000⟩)
  | .score2 => (⟨0, 177988909865077672596⟩, ⟨0, 177988851000613282860⟩)
  | .score3 => (⟨50693040627000000000, 0⟩, ⟨50693057392200000000, 0⟩)
  | .score4 => (⟨439239020883690924300, 0⟩, ⟨439239166148799148980, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨177988851000613282860, 0⟩, ⟨177988909865077672596, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨10138608125400000000, 0⟩, ⟨10138611478440000000, 0⟩)

def priceD7Chunk151_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk169 compactSamplesD7Chunk169_checked ⟨0, by decide⟩]

theorem priceD7Chunk151_ledger : (compactLinkedCheck geometryD7Chunk151 priceD7Chunk151_scores priceD7Chunk151 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk151) 9330821018910720000000000000000 565742673184500) = true := by decide +kernel

theorem priceD7Chunk151_checked : compactChargeCheck geometryD7Chunk151 priceD7Chunk151 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk151_ledger).1

theorem priceD7Chunk151_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk151) 9330821018910720000000000000000 565742673184500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk151_ledger).2

end Goldbach.DS6.Finite
