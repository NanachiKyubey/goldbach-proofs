import Goldbach.DoubleSieve6Data225GeometryD7Part13B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part37

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk063 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 191026062991750000000⟩, ⟨0, 191026035312750000000⟩)
  | .score2 => (⟨0, 390542095968147856670⟩, ⟨0, 390542039379981273510⟩)
  | .score3 => (⟨76410414125100000000, 0⟩, ⟨76410425196700000000, 0⟩)
  | .score4 => (⟨777688062222212670078, 0⟩, ⟨777688174906474995926, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨390542039379981273510, 0⟩, ⟨390542095968147856670, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨15282082825020000000, 0⟩, ⟨15282085039340000000, 0⟩)

def priceD7Chunk063_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk073 compactSamplesD7Chunk073_checked ⟨0, by decide⟩]

theorem priceD7Chunk063_ledger : (compactLinkedCheck geometryD7Chunk063 priceD7Chunk063_scores priceD7Chunk063 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk063) 9330821018910720000000000000000 857153433074400) = true := by decide +kernel

theorem priceD7Chunk063_checked : compactChargeCheck geometryD7Chunk063 priceD7Chunk063 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk063_ledger).1

theorem priceD7Chunk063_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk063) 9330821018910720000000000000000 857153433074400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk063_ledger).2

end Goldbach.DS6.Finite
