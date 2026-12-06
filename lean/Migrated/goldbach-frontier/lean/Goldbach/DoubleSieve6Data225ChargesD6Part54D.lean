import Goldbach.DoubleSieve6Data225GeometryD6Part54D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part113

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk269 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 10081456881339718800000000⟩, ⟨0, 10081450503836820600000000⟩)
  | .score2 => (⟨0, 3584516635656633880615896⟩, ⟨0, 3584514368100912359897652⟩)
  | .score3 => (⟨2016289899138354043263588, 0⟩, ⟨2016291174638806133205624, 0⟩)
  | .score4 => (⟨4032579495833192971422558, 0⟩, ⟨4032582046833905826219684, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3584514368100912359897652, 0⟩, ⟨3584516635656633880615896, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1008145050383682060000000, 0⟩, ⟨1008145688133971880000000, 0⟩)

def priceD6Chunk269_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk226 compactSamplesD6Chunk226_checked ⟨1, by decide⟩]

theorem priceD6Chunk269_ledger : (compactLinkedCheck geometryD6Chunk269 priceD6Chunk269_scores priceD6Chunk269 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk269) 146932807680000000000000 15320514401100) = true := by decide +kernel

theorem priceD6Chunk269_checked : compactChargeCheck geometryD6Chunk269 priceD6Chunk269 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk269_ledger).1

theorem priceD6Chunk269_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk269) 146932807680000000000000 15320514401100 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk269_ledger).2

end Goldbach.DS6.Finite
