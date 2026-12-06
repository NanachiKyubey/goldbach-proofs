import Goldbach.DoubleSieve6Data225GeometryD6Part54E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part114

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk270 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2318092202945298000000000⟩, ⟨0, 2318091905909592800000000⟩)
  | .score2 => (⟨0, 824210246816940667415160⟩, ⟨0, 824210141204285750032976⟩)
  | .score3 => (⟨463618334820080441808144, 0⟩, ⟨463618394227215541094040, 0⟩)
  | .score4 => (⟨842291110640723754446784, 0⟩, ⟨842291218578160670885544, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨824210141204285750032976, 0⟩, ⟨824210246816940667415160, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨231809190590959280000000, 0⟩, ⟨231809220294529800000000, 0⟩)

def priceD6Chunk270_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk227 compactSamplesD6Chunk227_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk227 compactSamplesD6Chunk227_checked ⟨1, by decide⟩]

theorem priceD6Chunk270_ledger : (compactLinkedCheck geometryD6Chunk270 priceD6Chunk270_scores priceD6Chunk270 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk270) 146932807680000000000000 3525017324400) = true := by decide +kernel

theorem priceD6Chunk270_checked : compactChargeCheck geometryD6Chunk270 priceD6Chunk270 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk270_ledger).1

theorem priceD6Chunk270_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk270) 146932807680000000000000 3525017324400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk270_ledger).2

end Goldbach.DS6.Finite
