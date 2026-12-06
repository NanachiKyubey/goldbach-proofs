import Goldbach.DoubleSieve6Data225GeometryD6Part32B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part71
import Goldbach.DoubleSieve6Data225SamplesD6Part72

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk159 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2596793248654812720000000⟩, ⟨0, 2596790536380373800000000⟩)
  | .score2 => (⟨0, 1923728255206026270863416⟩, ⟨0, 1923726245890301657129884⟩)
  | .score3 => (⟨1298930201720497279497294, 0⟩, ⟨1298931558530273408553404, 0⟩)
  | .score4 => (⟨2104759981414243378636902, 0⟩, ⟨2104762179781056043348372, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1923726245890301657129884, 0⟩, ⟨1923728255206026270863416, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨432798422730062300000000, 0⟩, ⟨432798874775802120000000, 0⟩)

def priceD6Chunk159_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk142 compactSamplesD6Chunk142_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk142 compactSamplesD6Chunk142_checked ⟨1, by decide⟩]

theorem priceD6Chunk159_ledger : (compactLinkedCheck geometryD6Chunk159 priceD6Chunk159_scores priceD6Chunk159 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk159) 146932807680000000000000 5947192890810) = true := by decide +kernel

theorem priceD6Chunk159_checked : compactChargeCheck geometryD6Chunk159 priceD6Chunk159 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk159_ledger).1

theorem priceD6Chunk159_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk159) 146932807680000000000000 5947192890810 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk159_ledger).2

def priceD6Chunk160 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 453251849590552920000000⟩, ⟨0, 453251671598642880000000⟩)
  | .score2 => (⟨0, 352529105553311260087064⟩, ⟨0, 352528967115202515887296⟩)
  | .score3 => (⟨251806481703403424451984, 0⟩, ⟨251806580587796902274706, 0⟩)
  | .score4 => (⟨386103154099783968512560, 0⟩, ⟨386103305722474356610790, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨352528967115202515887296, 0⟩, ⟨352529105553311260087064, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨75541945266440480000000, 0⟩, ⟨75541974931758820000000, 0⟩)

def priceD6Chunk160_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk143 compactSamplesD6Chunk143_checked ⟨0, by decide⟩]

theorem priceD6Chunk160_ledger : (compactLinkedCheck geometryD6Chunk160 priceD6Chunk160_scores priceD6Chunk160 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk160) 146932807680000000000000 1077126093180) = true := by decide +kernel

theorem priceD6Chunk160_checked : compactChargeCheck geometryD6Chunk160 priceD6Chunk160 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk160_ledger).1

theorem priceD6Chunk160_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk160) 146932807680000000000000 1077126093180 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk160_ledger).2

end Goldbach.DS6.Finite
