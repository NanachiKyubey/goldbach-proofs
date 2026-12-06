import Goldbach.DoubleSieve6Data225GeometryD6Part02B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part06
import Goldbach.DoubleSieve6Data225SamplesD6Part07
import Goldbach.DoubleSieve6Data225SamplesD6Part08

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk009 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 7378319912686470000000⟩, ⟨0, 7378317775005480000000⟩)
  | .score2 => (⟨0, 5634431173881262923400⟩, ⟨0, 5634429596123567297904⟩)
  | .score3 => (⟨3807684757575720000000, 0⟩, ⟨3807685752208530000000, 0⟩)
  | .score4 => (⟨5634428253803263388160, 0⟩, ⟨5634429831560583136000, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨5634429596123567297904, 0⟩, ⟨5634431173881262923400, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨1342320303909744, 0⟩, ⟨1342320679787400, 0⟩)
  | .rough => (⟨745733502172080000000, 0⟩, ⟨745733710993000000000, 0⟩)

def priceD6Chunk009_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk011 compactSamplesD6Chunk011_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk012 compactSamplesD6Chunk012_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk012 compactSamplesD6Chunk012_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk013 compactSamplesD6Chunk013_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk013 compactSamplesD6Chunk013_checked ⟨1, by decide⟩]

theorem priceD6Chunk009_ledger : (compactLinkedCheck geometryD6Chunk009 priceD6Chunk009_scores priceD6Chunk009 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk009) 146932807680000000000000 10890936000) = true := by decide +kernel

theorem priceD6Chunk009_checked : compactChargeCheck geometryD6Chunk009 priceD6Chunk009 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk009_ledger).1

theorem priceD6Chunk009_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk009) 146932807680000000000000 10890936000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk009_ledger).2

def priceD6Chunk010 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 4203238236541770000000⟩, ⟨0, 4203234558400020000000⟩)
  | .score2 => (⟨0, 383769510971758560260980⟩, ⟨0, 383769454803421452745952⟩)
  | .score3 => (⟨368136022182611460000000, 0⟩, ⟨368136074597450790000000, 0⟩)
  | .score4 => (⟨710804137559379762767756, 0⟩, ⟨710804240251212564744162, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨383769454803421452745952, 0⟩, ⟨383769510971758560260980, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨531010077493464, 0⟩, ⟨531010527976584, 0⟩)
  | .rough => (⟨61614034392257360000000, 0⟩, ⟨61614043365684940000000, 0⟩)

def priceD6Chunk010_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk014 compactSamplesD6Chunk014_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk014 compactSamplesD6Chunk014_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk015 compactSamplesD6Chunk015_checked ⟨0, by decide⟩]

theorem priceD6Chunk010_ledger : (compactLinkedCheck geometryD6Chunk010 priceD6Chunk010_scores priceD6Chunk010 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk010) 146932807680000000000000 788230638000) = true := by decide +kernel

theorem priceD6Chunk010_checked : compactChargeCheck geometryD6Chunk010 priceD6Chunk010 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk010_ledger).1

theorem priceD6Chunk010_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk010) 146932807680000000000000 788230638000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk010_ledger).2

end Goldbach.DS6.Finite
