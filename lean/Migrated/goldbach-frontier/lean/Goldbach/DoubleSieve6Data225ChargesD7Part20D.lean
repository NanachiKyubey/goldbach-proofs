import Goldbach.DoubleSieve6Data225GeometryD7Part20D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part55

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk100 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 107660792766420000000⟩, ⟨0, 107660759654300000000⟩)
  | .score2 => (⟨0, 1244079727682401014210⟩, ⟨0, 1244079345053626192150⟩)
  | .score3 => (⟨1399589875505900000000, 0⟩, ⟨1399590305963460000000, 0⟩)
  | .score4 => (⟨5646207636378027062490, 0⟩, ⟨5646209372924428936206, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1244079345053626192150, 0⟩, ⟨1244079727682401014210, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨107660759654300000000, 0⟩, ⟨107660792766420000000, 0⟩)

def priceD7Chunk100_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk110 compactSamplesD7Chunk110_checked ⟨0, by decide⟩]

theorem priceD7Chunk100_ledger : (compactLinkedCheck geometryD7Chunk100 priceD7Chunk100_scores priceD7Chunk100 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk100) 9330821018910720000000000000000 5996454359112000) = true := by decide +kernel

theorem priceD7Chunk100_checked : compactChargeCheck geometryD7Chunk100 priceD7Chunk100 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk100_ledger).1

theorem priceD7Chunk100_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk100) 9330821018910720000000000000000 5996454359112000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk100_ledger).2

end Goldbach.DS6.Finite
