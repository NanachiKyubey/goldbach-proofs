import Goldbach.DoubleSieve6Data225GeometryD6Part57B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part118

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk283 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1653377801159139600000000⟩, ⟨0, 1653377151720892400000000⟩)
  | .score2 => (⟨0, 367417087066966436105160⟩, ⟨0, 367416942747435323002040⟩)
  | .score3 => (⟨551125662127725742636920, 0⟩, ⟨551125878607119828028680, 0⟩)
  | .score4 => (⟨514383984386753727545640, 0⟩, ⟨514384186434201196009560, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨367416942747435323002040, 0⟩, ⟨367417087066966436105160, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨165337715172089240000000, 0⟩, ⟨165337780115913960000000, 0⟩)

def priceD6Chunk283_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk236 compactSamplesD6Chunk236_checked ⟨1, by decide⟩]

theorem priceD6Chunk283_ledger : (compactLinkedCheck geometryD6Chunk283 priceD6Chunk283_scores priceD6Chunk283 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk283) 146932807680000000000000 2524415309460) = true := by decide +kernel

theorem priceD6Chunk283_checked : compactChargeCheck geometryD6Chunk283 priceD6Chunk283 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk283_ledger).1

theorem priceD6Chunk283_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk283) 146932807680000000000000 2524415309460 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk283_ledger).2

end Goldbach.DS6.Finite
