import Goldbach.DoubleSieve6Data225GeometryD6Part24C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part53

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk118 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 21266030463855390000000⟩, ⟨0, 21266012837817210000000⟩)
  | .score2 => (⟨0, 69311487006241211985750⟩, ⟨0, 69311429558429390169250⟩)
  | .score3 => (⟨92152722297207910000000, 0⟩, ⟨92152798676706690000000, 0⟩)
  | .score4 => (⟨119877258677224936372350, 0⟩, ⟨119877358035819068368650, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨69311429558429390169250, 0⟩, ⟨69311487006241211985750, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨14177341891878140000000, 0⟩, ⟨14177353642570260000000, 0⟩)

def priceD6Chunk118_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk106 compactSamplesD6Chunk106_checked ⟨0, by decide⟩]

theorem priceD6Chunk118_ledger : (compactLinkedCheck geometryD6Chunk118 priceD6Chunk118_scores priceD6Chunk118 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk118) 146932807680000000000000 187133024520) = true := by decide +kernel

theorem priceD6Chunk118_checked : compactChargeCheck geometryD6Chunk118 priceD6Chunk118 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk118_ledger).1

theorem priceD6Chunk118_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk118) 146932807680000000000000 187133024520 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk118_ledger).2

def priceD6Chunk119 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 76693790139575610000000⟩, ⟨0, 76693772040061980000000⟩)
  | .score2 => (⟨0, 249964874627329636689250⟩, ⟨0, 249964815636339008831500⟩)
  | .score3 => (⟨306775088160247920000000, 0⟩, ⟨306775160558302440000000, 0⟩)
  | .score4 => (⟨393877140730165199442156, 0⟩, ⟨393877233684058163099442, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨249964815636339008831500, 0⟩, ⟨249964874627329636689250, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨51129181360041320000000, 0⟩, ⟨51129193426383740000000, 0⟩)

def priceD6Chunk119_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk106 compactSamplesD6Chunk106_checked ⟨1, by decide⟩]

theorem priceD6Chunk119_ledger : (compactLinkedCheck geometryD6Chunk119 priceD6Chunk119_scores priceD6Chunk119 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk119) 146932807680000000000000 678050635140) = true := by decide +kernel

theorem priceD6Chunk119_checked : compactChargeCheck geometryD6Chunk119 priceD6Chunk119 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk119_ledger).1

theorem priceD6Chunk119_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk119) 146932807680000000000000 678050635140 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk119_ledger).2

end Goldbach.DS6.Finite
