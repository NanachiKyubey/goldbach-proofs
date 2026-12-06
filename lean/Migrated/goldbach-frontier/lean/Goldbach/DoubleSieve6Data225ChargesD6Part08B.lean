import Goldbach.DoubleSieve6Data225GeometryD6Part08B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part21
import Goldbach.DoubleSieve6Data225SamplesD6Part22

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk040 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 29960993763869520000000⟩, ⟨0, 29960990707536690000000⟩)
  | .score2 => (⟨0, 122475301432165977558232⟩, ⟨0, 122475289176148681203264⟩)
  | .score3 => (⟨184840708012468140000000, 0⟩, ⟨184840726409651520000000, 0⟩)
  | .score4 => (⟨131352598471535708684828, 0⟩, ⟨131352611633130969772144, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨122475289176148681203264, 0⟩, ⟨122475301432165977558232, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨422896980604000, 0⟩, ⟨422896985536200, 0⟩)
  | .rough => (⟨20396890785628460000000, 0⟩, ⟨20396892828115880000000, 0⟩)

def priceD6Chunk040_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk042 compactSamplesD6Chunk042_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk043 compactSamplesD6Chunk043_checked ⟨0, by decide⟩]

theorem priceD6Chunk040_ledger : (compactLinkedCheck geometryD6Chunk040 priceD6Chunk040_scores priceD6Chunk040 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk040) 146932807680000000000000 278835698100) = true := by decide +kernel

theorem priceD6Chunk040_checked : compactChargeCheck geometryD6Chunk040 priceD6Chunk040 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk040_ledger).1

theorem priceD6Chunk040_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk040) 146932807680000000000000 278835698100 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk040_ledger).2

end Goldbach.DS6.Finite
