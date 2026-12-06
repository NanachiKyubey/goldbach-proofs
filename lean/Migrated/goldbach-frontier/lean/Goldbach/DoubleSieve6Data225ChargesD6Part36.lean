import Goldbach.DoubleSieve6Data225GeometryD6Part36
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part77

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk176 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 8082226491127444880000000⟩, ⟨0, 8082220819657340020000000⟩)
  | .score2 => (⟨0, 5388149300666079398059168⟩, ⟨0, 5388145519687197799414472⟩)
  | .score3 => (⟨3463808807249991156323714, 0⟩, ⟨3463811237879955075322216, 0⟩)
  | .score4 => (⟨5388145404226900375738186, 0⟩, ⟨5388149185205700953381384, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨5388145519687197799414472, 0⟩, ⟨5388149300666079398059168, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨115460297423676286, 0⟩, ⟨115460378444677784, 0⟩)
  | .rough => (⟨1154602974236762860000000, 0⟩, ⟨1154603784446777840000000, 0⟩)

def priceD6Chunk176_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk154 compactSamplesD6Chunk154_checked ⟨0, by decide⟩]

theorem priceD6Chunk176_ledger : (compactLinkedCheck geometryD6Chunk176 priceD6Chunk176_scores priceD6Chunk176 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk176) 146932807680000000000000 16336595700900) = true := by decide +kernel

theorem priceD6Chunk176_checked : compactChargeCheck geometryD6Chunk176 priceD6Chunk176 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk176_ledger).1

theorem priceD6Chunk176_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk176) 146932807680000000000000 16336595700900 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk176_ledger).2

end Goldbach.DS6.Finite
