import Goldbach.DoubleSieve6Data225GeometryD7Part39E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part107

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk195 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 402773150913260000000⟩, ⟨0, 402773052064460000000⟩)
  | .score2 => (⟨0, 2864162771484764122190⟩, ⟨0, 2864162068560419924990⟩)
  | .score3 => (⟨2819411364451220000000, 0⟩, ⟨2819412056392820000000, 0⟩)
  | .score4 => (⟨17959359226914934001866, 0⟩, ⟨17959363634511468204346, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2864162068560419924990, 0⟩, ⟨2864162771484764122190, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨402773052064460000000, 0⟩, ⟨402773150913260000000, 0⟩)

def priceD7Chunk195_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk214 compactSamplesD7Chunk214_checked ⟨0, by decide⟩]

theorem priceD7Chunk195_ledger : (compactLinkedCheck geometryD7Chunk195 priceD7Chunk195_scores priceD7Chunk195 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk195) 9330821018910720000000000000000 22344540932695800) = true := by decide +kernel

theorem priceD7Chunk195_checked : compactChargeCheck geometryD7Chunk195 priceD7Chunk195 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk195_ledger).1

theorem priceD7Chunk195_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk195) 9330821018910720000000000000000 22344540932695800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk195_ledger).2

end Goldbach.DS6.Finite
