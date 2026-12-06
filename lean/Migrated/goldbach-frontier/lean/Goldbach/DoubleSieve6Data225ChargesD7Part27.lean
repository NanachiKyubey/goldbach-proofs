import Goldbach.DoubleSieve6Data225GeometryD7Part27
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part75

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk131 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 653404413939944571190⟩, ⟨0, 653404330729979103340⟩)
  | .score3 => (⟨588064141703600000000, 0⟩, ⟨588064216592600000000, 0⟩)
  | .score4 => (⟨2592965656988362303380, 0⟩, ⟨2592965987198268528330, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨653404330729979103340, 0⟩, ⟨653404413939944571190, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨58806414170360000000, 0⟩, ⟨58806421659260000000, 0⟩)

def priceD7Chunk131_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk149 compactSamplesD7Chunk149_checked ⟨0, by decide⟩]

theorem priceD7Chunk131_ledger : (compactLinkedCheck geometryD7Chunk131 priceD7Chunk131_scores priceD7Chunk131 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk131) 9330821018910720000000000000000 3297506658924240) = true := by decide +kernel

theorem priceD7Chunk131_checked : compactChargeCheck geometryD7Chunk131 priceD7Chunk131 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk131_ledger).1

theorem priceD7Chunk131_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk131) 9330821018910720000000000000000 3297506658924240 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk131_ledger).2

end Goldbach.DS6.Finite
