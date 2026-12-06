import Goldbach.DoubleSieve6Data225GeometryD6Part25B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part55
import Goldbach.DoubleSieve6Data225SamplesD6Part56

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk124 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 309329883830141400000000⟩, ⟨0, 309329631547441800000000⟩)
  | .score2 => (⟨0, 618659478952391225201360⟩, ⟨0, 618658974387227489054320⟩)
  | .score3 => (⟨792032985183057380000000, 0⟩, ⟨792033638766431960000000, 0⟩)
  | .score4 => (⟨1618671792962931213431520, 0⟩, ⟨1618673109081634661421320, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨618658974387227489054320, 0⟩, ⟨618659478952391225201360, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨206219754364961200000000, 0⟩, ⟨206219922553427600000000, 0⟩)

def priceD6Chunk124_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk109 compactSamplesD6Chunk109_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk110 compactSamplesD6Chunk110_checked ⟨0, by decide⟩]

theorem priceD6Chunk124_ledger : (compactLinkedCheck geometryD6Chunk124 priceD6Chunk124_scores priceD6Chunk124 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk124) 146932807680000000000000 2591401356720) = true := by decide +kernel

theorem priceD6Chunk124_checked : compactChargeCheck geometryD6Chunk124 priceD6Chunk124 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk124_ledger).1

theorem priceD6Chunk124_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk124) 146932807680000000000000 2591401356720 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk124_ledger).2

def priceD6Chunk125 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 268027942100278020000000⟩, ⟨0, 268027722617755980000000⟩)
  | .score2 => (⟨0, 308517804333421182023312⟩, ⟨0, 308517555841517618106940⟩)
  | .score3 => (⟨292075910899931500000000, 0⟩, ⟨292076132333653200000000, 0⟩)
  | .score4 => (⟨2008446486869442176100894, 0⟩, ⟨2008448002564946730858296, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨308517555841517618106940, 0⟩, ⟨308517804333421182023312, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨210813007880010140000000, 0⟩, ⟨210813168069703000000000, 0⟩)

def priceD6Chunk125_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk110 compactSamplesD6Chunk110_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk111 compactSamplesD6Chunk111_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk111 compactSamplesD6Chunk111_checked ⟨1, by decide⟩]

theorem priceD6Chunk125_ledger : (compactLinkedCheck geometryD6Chunk125 priceD6Chunk125_scores priceD6Chunk125 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk125) 146932807680000000000000 2540237819400) = true := by decide +kernel

theorem priceD6Chunk125_checked : compactChargeCheck geometryD6Chunk125 priceD6Chunk125 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk125_ledger).1

theorem priceD6Chunk125_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk125) 146932807680000000000000 2540237819400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk125_ledger).2

end Goldbach.DS6.Finite
