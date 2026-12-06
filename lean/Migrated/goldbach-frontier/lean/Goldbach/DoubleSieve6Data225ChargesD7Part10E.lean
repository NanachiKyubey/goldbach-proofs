import Goldbach.DoubleSieve6Data225GeometryD7Part10E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part29

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk050 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 1565713603515891256560⟩, ⟨0, 1565712823560900297570⟩)
  | .score3 => (⟨1509794999117100000000, 0⟩, ⟨1509795751216800000000, 0⟩)
  | .score4 => (⟨5233954980343980594486, 0⟩, ⟨5233957587622434180688, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1565712823560900297570, 0⟩, ⟨1565713603515891256560, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨100652999941140000000, 0⟩, ⟨100653050081120000000, 0⟩)

def priceD7Chunk050_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk058 compactSamplesD7Chunk058_checked ⟨0, by decide⟩]

theorem priceD7Chunk050_ledger : (compactLinkedCheck geometryD7Chunk050 priceD7Chunk050_scores priceD7Chunk050 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk050) 9330821018910720000000000000000 5646033274928760) = true := by decide +kernel

theorem priceD7Chunk050_checked : compactChargeCheck geometryD7Chunk050 priceD7Chunk050 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk050_ledger).1

theorem priceD7Chunk050_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk050) 9330821018910720000000000000000 5646033274928760 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk050_ledger).2

end Goldbach.DS6.Finite
