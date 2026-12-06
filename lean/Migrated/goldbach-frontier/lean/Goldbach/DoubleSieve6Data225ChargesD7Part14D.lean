import Goldbach.DoubleSieve6Data225GeometryD7Part14D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part40

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk070 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 389021846849730000000⟩, ⟨0, 389021729879880000000⟩)
  | .score2 => (⟨0, 1517665039549711316970⟩, ⟨0, 1517664583223020505320⟩)
  | .score3 => (⟨950942006373040000000, 0⟩, ⟨950942292299340000000, 0⟩)
  | .score4 => (⟨4476150391105016787528, 0⟩, ⟨4476151736980065943938, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1517664583223020505320, 0⟩, ⟨1517665039549711316970, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨86449273306640000000, 0⟩, ⟨86449299299940000000, 0⟩)

def priceD7Chunk070_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk080 compactSamplesD7Chunk080_checked ⟨0, by decide⟩]

theorem priceD7Chunk070_ledger : (compactLinkedCheck geometryD7Chunk070 priceD7Chunk070_scores priceD7Chunk070 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk070) 9330821018910720000000000000000 4837063578669000) = true := by decide +kernel

theorem priceD7Chunk070_checked : compactChargeCheck geometryD7Chunk070 priceD7Chunk070 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk070_ledger).1

theorem priceD7Chunk070_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk070) 9330821018910720000000000000000 4837063578669000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk070_ledger).2

end Goldbach.DS6.Finite
