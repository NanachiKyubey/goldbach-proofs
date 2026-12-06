import Goldbach.DoubleSieve6Data225GeometryD7Part27C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part76

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk133 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨187680315269840000000, 0⟩, ⟨187680351895080000000, 0⟩)
  | .score2 => (⟨0, 854987837036775353010⟩, ⟨0, 854987670188544238980⟩)
  | .score3 => (⟨1032241733984120000000, 0⟩, ⟨1032241935422940000000, 0⟩)
  | .score4 => (⟨4160990950123177724596, 0⟩, ⟨4160991762127846232202, 0⟩)
  | .residual1 => (⟨187680315269840000000, 0⟩, ⟨187680351895080000000, 0⟩)
  | .residual2 => (⟨854987670188544238980, 0⟩, ⟨854987837036775353010, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨93840157634920000000, 0⟩, ⟨93840175947540000000, 0⟩)

def priceD7Chunk133_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk151 compactSamplesD7Chunk151_checked ⟨0, by decide⟩]

theorem priceD7Chunk133_ledger : (compactLinkedCheck geometryD7Chunk133 priceD7Chunk133_scores priceD7Chunk133 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk133) 9330821018910720000000000000000 5260331957368320) = true := by decide +kernel

theorem priceD7Chunk133_checked : compactChargeCheck geometryD7Chunk133 priceD7Chunk133 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk133_ledger).1

theorem priceD7Chunk133_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk133) 9330821018910720000000000000000 5260331957368320 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk133_ledger).2

end Goldbach.DS6.Finite
