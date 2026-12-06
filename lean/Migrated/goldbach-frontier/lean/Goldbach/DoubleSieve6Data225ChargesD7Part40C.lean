import Goldbach.DoubleSieve6Data225GeometryD7Part40C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part110

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk200 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 489848862557400000000⟩, ⟨0, 489848205326760000000⟩)
  | .score2 => (⟨0, 3374512040674758197340⟩, ⟨0, 3374507513089052268516⟩)
  | .score3 => (⟨3918785642614080000000, 0⟩, ⟨3918790900459200000000, 0⟩)
  | .score4 => (⟨21912927664099613061060, 0⟩, ⟨21912957064732944651900, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3374507513089052268516, 0⟩, ⟨3374512040674758197340, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨489848205326760000000, 0⟩, ⟨489848862557400000000, 0⟩)

def priceD7Chunk200_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk219 compactSamplesD7Chunk219_checked ⟨0, by decide⟩]

theorem priceD7Chunk200_ledger : (compactLinkedCheck geometryD7Chunk200 priceD7Chunk200_scores priceD7Chunk200 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk200) 9330821018910720000000000000000 27046368428184000) = true := by decide +kernel

theorem priceD7Chunk200_checked : compactChargeCheck geometryD7Chunk200 priceD7Chunk200 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk200_ledger).1

theorem priceD7Chunk200_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk200) 9330821018910720000000000000000 27046368428184000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk200_ledger).2

end Goldbach.DS6.Finite
