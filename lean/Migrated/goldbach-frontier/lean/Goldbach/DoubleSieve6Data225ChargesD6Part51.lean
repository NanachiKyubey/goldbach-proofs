import Goldbach.DoubleSieve6Data225GeometryD6Part51
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part108

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk251 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 11156673065997862260000000⟩, ⟨0, 11156663940385927680000000⟩)
  | .score2 => (⟨0, 4407572864203952927729388⟩, ⟨0, 4407569259025303864835584⟩)
  | .score3 => (⟨3718887732202777218090496, 0⟩, ⟨3718890774073219286714172, 0⟩)
  | .score4 => (⟨4958516439097661383316736, 0⟩, ⟨4958520494924478093499602, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4407569259025303864835584, 0⟩, ⟨4407572864203952927729388, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1239629326709547520000000, 0⟩, ⟨1239630340666429140000000, 0⟩)

def priceD6Chunk251_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk216 compactSamplesD6Chunk216_checked ⟨1, by decide⟩]

theorem priceD6Chunk251_ledger : (compactLinkedCheck geometryD6Chunk251 priceD6Chunk251_scores priceD6Chunk251 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk251) 146932807680000000000000 18409619428200) = true := by decide +kernel

theorem priceD6Chunk251_checked : compactChargeCheck geometryD6Chunk251 priceD6Chunk251 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk251_ledger).1

theorem priceD6Chunk251_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk251) 146932807680000000000000 18409619428200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk251_ledger).2

end Goldbach.DS6.Finite
