import Goldbach.DoubleSieve6Data225GeometryD6Part31B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part68

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk153 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1591079899663609800000000⟩, ⟨0, 1591078963076951400000000⟩)
  | .score2 => (⟨0, 1037148063181158158631536⟩, ⟨0, 1037147452665596390649648⟩)
  | .score3 => (⟨848575425759987905640648, 0⟩, ⟨848575925272859897818536, 0⟩)
  | .score4 => (⟨1037147431451210216290296, 0⟩, ⟨1037148041966759496450072, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1037147452665596390649648, 0⟩, ⟨1037148063181158158631536, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨21214386174359352, 0⟩, ⟨21214398662181464, 0⟩)
  | .rough => (⟨212143861743593520000000, 0⟩, ⟨212143986621814640000000, 0⟩)

def priceD6Chunk153_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk135 compactSamplesD6Chunk135_checked ⟨0, by decide⟩]

theorem priceD6Chunk153_ledger : (compactLinkedCheck geometryD6Chunk153 priceD6Chunk153_scores priceD6Chunk153 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk153) 146932807680000000000000 3073892068800) = true := by decide +kernel

theorem priceD6Chunk153_checked : compactChargeCheck geometryD6Chunk153 priceD6Chunk153 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk153_ledger).1

theorem priceD6Chunk153_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk153) 146932807680000000000000 3073892068800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk153_ledger).2

end Goldbach.DS6.Finite
