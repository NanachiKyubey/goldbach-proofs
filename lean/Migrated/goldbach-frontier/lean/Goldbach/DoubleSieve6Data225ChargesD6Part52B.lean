import Goldbach.DoubleSieve6Data225GeometryD6Part52B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part111

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk260 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3732911083917254020000000⟩, ⟨0, 3732909679824308340000000⟩)
  | .score2 => (⟨0, 1397112387647215261397672⟩, ⟨0, 1397111862138944713724424⟩)
  | .score3 => (⟨982344573997772093172456, 0⟩, ⟨982344943495886133320968, 0⟩)
  | .score4 => (⟨1571751169080048156103596, 0⟩, ⟨1571751760276974456623388, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1397111862138944713724424, 0⟩, ⟨1397112387647215261397672, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨392937861034137720000000, 0⟩, ⟨392938008833395160000000, 0⟩)

def priceD6Chunk260_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk222 compactSamplesD6Chunk222_checked ⟨0, by decide⟩]

theorem priceD6Chunk260_ledger : (compactLinkedCheck geometryD6Chunk260 priceD6Chunk260_scores priceD6Chunk260 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk260) 146932807680000000000000 5939429282100) = true := by decide +kernel

theorem priceD6Chunk260_checked : compactChargeCheck geometryD6Chunk260 priceD6Chunk260 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk260_ledger).1

theorem priceD6Chunk260_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk260) 146932807680000000000000 5939429282100 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk260_ledger).2

end Goldbach.DS6.Finite
