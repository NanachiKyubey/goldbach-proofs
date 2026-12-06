import Goldbach.DoubleSieve6Data225GeometryD6Part35C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part76

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk173 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2320726263213439760000000⟩, ⟨0, 2320723718821550560000000⟩)
  | .score2 => (⟨0, 1547150355894885642898336⟩, ⟨0, 1547148659634159286913216⟩)
  | .score3 => (⟨773574561889451525611664, 0⟩, ⟨773575410020069142793144, 0⟩)
  | .score4 => (⟨1694496149449165124563760, 0⟩, ⟨1694498007258530355001960, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1547148659634159286913216, 0⟩, ⟨1547150355894885642898336, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨331531959831650080000000, 0⟩, ⟨331532323316205680000000, 0⟩)

def priceD6Chunk173_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk152 compactSamplesD6Chunk152_checked ⟨1, by decide⟩]

theorem priceD6Chunk173_ledger : (compactLinkedCheck geometryD6Chunk173 priceD6Chunk173_scores priceD6Chunk173 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk173) 146932807680000000000000 4763888205840) = true := by decide +kernel

theorem priceD6Chunk173_checked : compactChargeCheck geometryD6Chunk173 priceD6Chunk173 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk173_ledger).1

theorem priceD6Chunk173_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk173) 146932807680000000000000 4763888205840 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk173_ledger).2

end Goldbach.DS6.Finite
