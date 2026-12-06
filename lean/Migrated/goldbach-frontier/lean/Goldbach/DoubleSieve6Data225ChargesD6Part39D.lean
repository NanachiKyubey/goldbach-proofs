import Goldbach.DoubleSieve6Data225GeometryD6Part39D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part82

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk194 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2606820700509283470000000⟩, ⟨0, 2606820249289874240000000⟩)
  | .score2 => (⟨0, 1499347397268118769354268⟩, ⟨0, 1499347137743308837590656⟩)
  | .score3 => (⟨920054174963246798942656, 0⟩, ⟨920054334217150630479018, 0⟩)
  | .score4 => (⟨1499347107074835316533312, 0⟩, ⟨1499347366599639939833286, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1499347137743308837590656, 0⟩, ⟨1499347397268118769354268, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨30668473521057344, 0⟩, ⟨30668478829520982, 0⟩)
  | .rough => (⟨306684735210573440000000, 0⟩, ⟨306684788295209820000000, 0⟩)

def priceD6Chunk194_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk163 compactSamplesD6Chunk163_checked ⟨1, by decide⟩]

theorem priceD6Chunk194_ledger : (compactLinkedCheck geometryD6Chunk194 priceD6Chunk194_scores priceD6Chunk194 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk194) 146932807680000000000000 4545463910400) = true := by decide +kernel

theorem priceD6Chunk194_checked : compactChargeCheck geometryD6Chunk194 priceD6Chunk194 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk194_ledger).1

theorem priceD6Chunk194_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk194) 146932807680000000000000 4545463910400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk194_ledger).2

end Goldbach.DS6.Finite
