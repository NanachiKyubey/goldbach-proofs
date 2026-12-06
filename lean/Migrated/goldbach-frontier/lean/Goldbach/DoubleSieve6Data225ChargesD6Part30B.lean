import Goldbach.DoubleSieve6Data225GeometryD6Part30B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part66

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk148 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 5588645392688947540000000⟩, ⟨0, 5588641220006227460000000⟩)
  | .score2 => (⟨0, 3725762424171692272791944⟩, ⟨0, 3725759642384086495838056⟩)
  | .score3 => (⟨2395131871593508625625322, 0⟩, ⟨2395133659886043335872178, 0⟩)
  | .score4 => (⟨3725759562546354781463378, 0⟩, ⟨3725762344333900948664122, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3725759642384086495838056, 0⟩, ⟨3725762424171692272791944, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨79837731714374678, 0⟩, ⟨79837791324127822, 0⟩)
  | .rough => (⟨798377317143746780000000, 0⟩, ⟨798377913241278220000000, 0⟩)

def priceD6Chunk148_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk132 compactSamplesD6Chunk132_checked ⟨0, by decide⟩]

theorem priceD6Chunk148_ledger : (compactLinkedCheck geometryD6Chunk148 priceD6Chunk148_scores priceD6Chunk148 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk148) 146932807680000000000000 11236139917020) = true := by decide +kernel

theorem priceD6Chunk148_checked : compactChargeCheck geometryD6Chunk148 priceD6Chunk148 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk148_ledger).1

theorem priceD6Chunk148_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk148) 146932807680000000000000 11236139917020 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk148_ledger).2

end Goldbach.DS6.Finite
