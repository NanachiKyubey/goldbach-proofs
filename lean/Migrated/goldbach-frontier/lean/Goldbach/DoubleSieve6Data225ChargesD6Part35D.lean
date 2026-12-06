import Goldbach.DoubleSieve6Data225GeometryD6Part35D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part77

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk174 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3031170343001494540000000⟩, ⟨0, 3031167340346594260000000⟩)
  | .score2 => (⟨0, 2020779593565305445401144⟩, ⟨0, 2020777591796001053094536⟩)
  | .score3 => (⟨866047811527598360000000, 0⟩, ⟨866048669428998440000000, 0⟩)
  | .score4 => (⟨2309460123467882879128006, 0⟩, ⟨2309462411204249139651274, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2020777591796001053094536, 0⟩, ⟨2020779593565305445401144, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨433023905763799180000000, 0⟩, ⟨433024334714499220000000, 0⟩)

def priceD6Chunk174_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk153 compactSamplesD6Chunk153_checked ⟨0, by decide⟩]

theorem priceD6Chunk174_ledger : (compactLinkedCheck geometryD6Chunk174 priceD6Chunk174_scores priceD6Chunk174 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk174) 146932807680000000000000 6168281318730) = true := by decide +kernel

theorem priceD6Chunk174_checked : compactChargeCheck geometryD6Chunk174 priceD6Chunk174 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk174_ledger).1

theorem priceD6Chunk174_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk174) 146932807680000000000000 6168281318730 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk174_ledger).2

end Goldbach.DS6.Finite
