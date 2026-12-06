import Goldbach.DoubleSieve6Data225GeometryD6Part27B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part59
import Goldbach.DoubleSieve6Data225SamplesD6Part60

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk134 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1355093941676674500000000⟩, ⟨0, 1355093638666375860000000⟩)
  | .score2 => (⟨0, 1472200407286405112137500⟩, ⟨0, 1472200078090124802723500⟩)
  | .score3 => (⟨744933110698415640000000, 0⟩, ⟨744933239064422220000000, 0⟩)
  | .score4 => (⟨2296314365181731002625484, 0⟩, ⟨2296314872996537661742756, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1472200078090124802723500, 0⟩, ⟨1472200407286405112137500, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨301131919703639080000000, 0⟩, ⟨301131987039261000000000, 0⟩)

def priceD6Chunk134_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk117 compactSamplesD6Chunk117_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk117 compactSamplesD6Chunk117_checked ⟨1, by decide⟩]

theorem priceD6Chunk134_ledger : (compactLinkedCheck geometryD6Chunk134 priceD6Chunk134_scores priceD6Chunk134 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk134) 146932807680000000000000 3997768266000) = true := by decide +kernel

theorem priceD6Chunk134_checked : compactChargeCheck geometryD6Chunk134 priceD6Chunk134 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk134_ledger).1

theorem priceD6Chunk134_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk134) 146932807680000000000000 3997768266000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk134_ledger).2

def priceD6Chunk135 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2019871736378130630000000⟩, ⟨0, 2019869611914765990000000⟩)
  | .score2 => (⟨0, 1404835004055401926732866⟩, ⟨0, 1404833533357094711428878⟩)
  | .score3 => (⟨513541918377254970000000, 0⟩, ⟨513542534251890090000000, 0⟩)
  | .score4 => (⟨3228454937863193242113278, 0⟩, ⟨3228458428738845650789474, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1417578240928420153311778, 0⟩, ⟨1417579698249944240444166, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨427697262944896940000000, 0⟩, ⟨427697725400799860000000, 0⟩)

def priceD6Chunk135_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk118 compactSamplesD6Chunk118_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk118 compactSamplesD6Chunk118_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk119 compactSamplesD6Chunk119_checked ⟨0, by decide⟩]

theorem priceD6Chunk135_ledger : (compactLinkedCheck geometryD6Chunk135 priceD6Chunk135_scores priceD6Chunk135 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk135) 146932807680000000000000 5500117134900) = true := by decide +kernel

theorem priceD6Chunk135_checked : compactChargeCheck geometryD6Chunk135 priceD6Chunk135 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk135_ledger).1

theorem priceD6Chunk135_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk135) 146932807680000000000000 5500117134900 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk135_ledger).2

end Goldbach.DS6.Finite
