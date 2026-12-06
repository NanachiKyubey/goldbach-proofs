import Goldbach.DoubleSieve6Data225GeometryD7Part11
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part30

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk051 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨177129668591640000000, 0⟩, ⟨177129804811960000000, 0⟩)
  | .score2 => (⟨0, 1200546007091833391990⟩, ⟨0, 1200545083821119948910⟩)
  | .score3 => (⟨1461319765881030000000, 0⟩, ⟨1461320889698670000000, 0⟩)
  | .score4 => (⟨4625051561197666183422, 0⟩, ⟨4625055118060887868358, 0⟩)
  | .residual1 => (⟨177129668591640000000, 0⟩, ⟨177129804811960000000, 0⟩)
  | .residual2 => (⟨1200545083821119948910, 0⟩, ⟨1200546007091833391990, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨88564834295820000000, 0⟩, ⟨88564902405980000000, 0⟩)

def priceD7Chunk051_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk059 compactSamplesD7Chunk059_checked ⟨0, by decide⟩]

theorem priceD7Chunk051_ledger : (compactLinkedCheck geometryD7Chunk051 priceD7Chunk051_scores priceD7Chunk051 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk051) 9330821018910720000000000000000 4962166678147140) = true := by decide +kernel

theorem priceD7Chunk051_checked : compactChargeCheck geometryD7Chunk051 priceD7Chunk051 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk051_ledger).1

theorem priceD7Chunk051_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk051) 9330821018910720000000000000000 4962166678147140 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk051_ledger).2

end Goldbach.DS6.Finite
