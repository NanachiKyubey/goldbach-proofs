import Goldbach.DoubleSieve6Data225GeometryD7Part05
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part15

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk021 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 328353135505960000000⟩, ⟨0, 328353117225680000000⟩)
  | .score2 => (⟨0, 2882210026104111915490⟩, ⟨0, 2882209865643922568420⟩)
  | .score3 => (⟨2216383541273340000000, 0⟩, ⟨2216383664665230000000, 0⟩)
  | .score4 => (⟨8500695713641063757268, 0⟩, ⟨8500696186897109422746, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2882209865643922568420, 0⟩, ⟨2882210026104111915490, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨164176558612840000000, 0⟩, ⟨164176567752980000000, 0⟩)

def priceD7Chunk021_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk029 compactSamplesD7Chunk029_checked ⟨0, by decide⟩]

theorem priceD7Chunk021_ledger : (compactLinkedCheck geometryD7Chunk021 priceD7Chunk021_scores priceD7Chunk021 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk021) 9330821018910720000000000000000 9215972544868740) = true := by decide +kernel

theorem priceD7Chunk021_checked : compactChargeCheck geometryD7Chunk021 priceD7Chunk021 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk021_ledger).1

theorem priceD7Chunk021_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk021) 9330821018910720000000000000000 9215972544868740 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk021_ledger).2

end Goldbach.DS6.Finite
