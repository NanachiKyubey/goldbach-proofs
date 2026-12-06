import Goldbach.DoubleSieve6Data225GeometryD6Part17
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part35

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk081 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1774338981957175900000000⟩, ⟨0, 1774338649340036500000000⟩)
  | .score2 => (⟨0, 1464533362954914333461940⟩, ⟨0, 1464533088413858370975900⟩)
  | .score3 => (⟨506953899811439000000000, 0⟩, ⟨506953994844907400000000, 0⟩)
  | .score4 => (⟨1689845656766263584748000, 0⟩, ⟨1689845973544364873456800, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1464533088413858370975900, 0⟩, ⟨1464533362954914333461940, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨253476949905719500000000, 0⟩, ⟨253476997422453700000000, 0⟩)

def priceD6Chunk081_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk069 compactSamplesD6Chunk069_checked ⟨0, by decide⟩]

theorem priceD6Chunk081_ledger : (compactLinkedCheck geometryD6Chunk081 priceD6Chunk081_scores priceD6Chunk081 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk081) 146932807680000000000000 3582032025600) = true := by decide +kernel

theorem priceD6Chunk081_checked : compactChargeCheck geometryD6Chunk081 priceD6Chunk081 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk081_ledger).1

theorem priceD6Chunk081_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk081) 146932807680000000000000 3582032025600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk081_ledger).2

end Goldbach.DS6.Finite
