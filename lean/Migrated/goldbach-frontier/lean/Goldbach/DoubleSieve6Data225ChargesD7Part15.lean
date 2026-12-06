import Goldbach.DoubleSieve6Data225GeometryD7Part15
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part41

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk071 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 479529538997700000000⟩, ⟨0, 479529296582400000000⟩)
  | .score2 => (⟨0, 2983738384048176693540⟩, ⟨0, 2983736875686800244480⟩)
  | .score3 => (⟨2397646482912000000000, 0⟩, ⟨2397647694988500000000, 0⟩)
  | .score4 => (⟨9974207431615561807104, 0⟩, ⟨9974212473852822449292, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2983736875686800244480, 0⟩, ⟨2983738384048176693540, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨191811718632960000000, 0⟩, ⟨191811815599080000000, 0⟩)

def priceD7Chunk071_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk081 compactSamplesD7Chunk081_checked ⟨0, by decide⟩]

theorem priceD7Chunk071_ledger : (compactLinkedCheck geometryD7Chunk071 priceD7Chunk071_scores priceD7Chunk071 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk071) 9330821018910720000000000000000 10716926070280500) = true := by decide +kernel

theorem priceD7Chunk071_checked : compactChargeCheck geometryD7Chunk071 priceD7Chunk071 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk071_ledger).1

theorem priceD7Chunk071_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk071) 9330821018910720000000000000000 10716926070280500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk071_ledger).2

end Goldbach.DS6.Finite
