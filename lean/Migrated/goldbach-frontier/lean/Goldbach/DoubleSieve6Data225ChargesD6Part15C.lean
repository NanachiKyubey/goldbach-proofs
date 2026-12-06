import Goldbach.DoubleSieve6Data225GeometryD6Part15C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part31
import Goldbach.DoubleSieve6Data225SamplesD6Part32

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk073 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 330777946033659480000000⟩, ⟨0, 330777878277855000000000⟩)
  | .score2 => (⟨0, 343028891639387384973548⟩, ⟨0, 343028821374126984135500⟩)
  | .score3 => (⟨330777878277855000000000, 0⟩, ⟨330777946033659480000000, 0⟩)
  | .score4 => (⟨343028766244480604493000, 0⟩, ⟨343028836509729712696968, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨343028821374126984135500, 0⟩, ⟨343028891639387384973548, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨55129646379642500, 0⟩, ⟨55129657672276580, 0⟩)
  | .rough => (⟨55129646379642500000000, 0⟩, ⟨55129657672276580000000, 0⟩)

def priceD6Chunk073_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk062 compactSamplesD6Chunk062_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk063 compactSamplesD6Chunk063_checked ⟨0, by decide⟩]

theorem priceD6Chunk073_ledger : (compactLinkedCheck geometryD6Chunk073 priceD6Chunk073_scores priceD6Chunk073 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk073) 146932807680000000000000 808054763850) = true := by decide +kernel

theorem priceD6Chunk073_checked : compactChargeCheck geometryD6Chunk073 priceD6Chunk073 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk073_ledger).1

theorem priceD6Chunk073_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk073) 146932807680000000000000 808054763850 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk073_ledger).2

def priceD6Chunk074 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 288524803540465920000000⟩, ⟨0, 288524729541168240000000⟩)
  | .score2 => (⟨0, 299210829366739996836992⟩, ⟨0, 299210752626747595165624⟩)
  | .score3 => (⟨288524729541168240000000, 0⟩, ⟨288524803540465920000000, 0⟩)
  | .score4 => (⟨299210704539292671637584, 0⟩, ⟨299210781279272740092672, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨299210752626747595165624, 0⟩, ⟨299210829366739996836992, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨48087454923528040, 0⟩, ⟨48087467256744320, 0⟩)
  | .rough => (⟨48087454923528040000000, 0⟩, ⟨48087467256744320000000, 0⟩)

def priceD6Chunk074_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk063 compactSamplesD6Chunk063_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk064 compactSamplesD6Chunk064_checked ⟨0, by decide⟩]

theorem priceD6Chunk074_ledger : (compactLinkedCheck geometryD6Chunk074 priceD6Chunk074_scores priceD6Chunk074 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk074) 146932807680000000000000 705124768350) = true := by decide +kernel

theorem priceD6Chunk074_checked : compactChargeCheck geometryD6Chunk074 priceD6Chunk074 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk074_ledger).1

theorem priceD6Chunk074_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk074) 146932807680000000000000 705124768350 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk074_ledger).2

end Goldbach.DS6.Finite
