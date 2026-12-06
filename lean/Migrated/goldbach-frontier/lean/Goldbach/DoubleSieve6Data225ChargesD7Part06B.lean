import Goldbach.DoubleSieve6Data225GeometryD7Part06B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part18

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk027 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 3258207308559125014470⟩, ⟨0, 3258205926081974319690⟩)
  | .score3 => (⟨3141842449820700000000, 0⟩, ⟨3141843782924100000000, 0⟩)
  | .score4 => (⟨10891718377204510454062, 0⟩, ⟨10891722998628732831106, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3258205926081974319690, 0⟩, ⟨3258207308559125014470, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨209456163321380000000, 0⟩, ⟨209456252194940000000, 0⟩)

def priceD7Chunk027_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk035 compactSamplesD7Chunk035_checked ⟨0, by decide⟩]

theorem priceD7Chunk027_ledger : (compactLinkedCheck geometryD7Chunk027 priceD7Chunk027_scores priceD7Chunk027 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk027) 9330821018910720000000000000000 11745213314982000) = true := by decide +kernel

theorem priceD7Chunk027_checked : compactChargeCheck geometryD7Chunk027 priceD7Chunk027 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk027_ledger).1

theorem priceD7Chunk027_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk027) 9330821018910720000000000000000 11745213314982000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk027_ledger).2

end Goldbach.DS6.Finite
