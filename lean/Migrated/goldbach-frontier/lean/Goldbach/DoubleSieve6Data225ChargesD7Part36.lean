import Goldbach.DoubleSieve6Data225GeometryD7Part36
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part98

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk176 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨408160905697350000000, 0⟩, ⟨408161080336830000000, 0⟩)
  | .score2 => (⟨0, 2055921211922605473098⟩, ⟨0, 2055920332257618613410⟩)
  | .score3 => (⟨2721072704649000000000, 0⟩, ⟨2721073868912200000000, 0⟩)
  | .score4 => (⟨12126047857592608479150, 0⟩, ⟨12126053045954998764870, 0⟩)
  | .residual1 => (⟨408160905697350000000, 0⟩, ⟨408161080336830000000, 0⟩)
  | .residual2 => (⟨2055920332257618613410, 0⟩, ⟨2055921211922605473098, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨272107270464900000000, 0⟩, ⟨272107386891220000000, 0⟩)

def priceD7Chunk176_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk195 compactSamplesD7Chunk195_checked ⟨0, by decide⟩]

theorem priceD7Chunk176_ledger : (compactLinkedCheck geometryD7Chunk176 priceD7Chunk176_scores priceD7Chunk176 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk176) 9330821018910720000000000000000 15159195928863000) = true := by decide +kernel

theorem priceD7Chunk176_checked : compactChargeCheck geometryD7Chunk176 priceD7Chunk176 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk176_ledger).1

theorem priceD7Chunk176_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk176) 9330821018910720000000000000000 15159195928863000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk176_ledger).2

end Goldbach.DS6.Finite
