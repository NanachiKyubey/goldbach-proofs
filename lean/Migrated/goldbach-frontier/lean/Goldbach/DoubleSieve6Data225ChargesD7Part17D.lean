import Goldbach.DoubleSieve6Data225GeometryD7Part17D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part47

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk084 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 142141666412250000000⟩, ⟨0, 142141624898700000000⟩)
  | .score2 => (⟨0, 884436748011963477450⟩, ⟨0, 884436489705514093740⟩)
  | .score3 => (⟨710708124493500000000, 0⟩, ⟨710708332061250000000, 0⟩)
  | .score4 => (⟨2956545223640795409252, 0⟩, ⟨2956546087122467694510, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨884436489705514093740, 0⟩, ⟨884436748011963477450, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨56856649959480000000, 0⟩, ⟨56856666564900000000, 0⟩)

def priceD7Chunk084_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk094 compactSamplesD7Chunk094_checked ⟨0, by decide⟩]

theorem priceD7Chunk084_ledger : (compactLinkedCheck geometryD7Chunk084 priceD7Chunk084_scores priceD7Chunk084 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk084) 9330821018910720000000000000000 3179974198401000) = true := by decide +kernel

theorem priceD7Chunk084_checked : compactChargeCheck geometryD7Chunk084 priceD7Chunk084 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk084_ledger).1

theorem priceD7Chunk084_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk084) 9330821018910720000000000000000 3179974198401000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk084_ledger).2

end Goldbach.DS6.Finite
