import Goldbach.DoubleSieve6Data225GeometryD6Part33
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part72

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk161 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 796867790001883560000000⟩, ⟨0, 796867322535410880000000⟩)
  | .score2 => (⟨0, 619785864100449657317352⟩, ⟨0, 619785500515529620232896⟩)
  | .score3 => (⟨398433661267705440000000, 0⟩, ⟨398433895000941780000000, 0⟩)
  | .score4 => (⟨708326291995371869804816, 0⟩, ⟨708326707520998108376142, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨619785500515529620232896, 0⟩, ⟨619785864100449657317352, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨132811220422568480000000, 0⟩, ⟨132811298333647260000000, 0⟩)

def priceD6Chunk161_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk143 compactSamplesD6Chunk143_checked ⟨1, by decide⟩]

theorem priceD6Chunk161_ledger : (compactLinkedCheck geometryD6Chunk161 priceD6Chunk161_scores priceD6Chunk161 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk161) 146932807680000000000000 1881455986260) = true := by decide +kernel

theorem priceD6Chunk161_checked : compactChargeCheck geometryD6Chunk161 priceD6Chunk161 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk161_ledger).1

theorem priceD6Chunk161_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk161) 146932807680000000000000 1881455986260 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk161_ledger).2

end Goldbach.DS6.Finite
