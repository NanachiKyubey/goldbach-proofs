import Goldbach.DoubleSieve6Data225GeometryD7Part39B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part106

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk192 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 957989877589540000000⟩, ⟨0, 957989723621840000000⟩)
  | .score2 => (⟨0, 7238141281812538777586⟩, ⟨0, 7238140118501744471656⟩)
  | .score3 => (⟨7184922927163800000000, 0⟩, ⟨7184924081921550000000, 0⟩)
  | .score4 => (⟨42691359241791427079640, 0⟩, ⟨42691366103128485562590, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨7238140118501744471656, 0⟩, ⟨7238141281812538777586, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨957989723621840000000, 0⟩, ⟨957989877589540000000, 0⟩)

def priceD7Chunk192_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk211 compactSamplesD7Chunk211_checked ⟨0, by decide⟩]

theorem priceD7Chunk192_ledger : (compactLinkedCheck geometryD7Chunk192 priceD7Chunk192_scores priceD7Chunk192 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk192) 9330821018910720000000000000000 53114657817362400) = true := by decide +kernel

theorem priceD7Chunk192_checked : compactChargeCheck geometryD7Chunk192 priceD7Chunk192 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk192_ledger).1

theorem priceD7Chunk192_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk192) 9330821018910720000000000000000 53114657817362400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk192_ledger).2

end Goldbach.DS6.Finite
