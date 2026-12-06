import Goldbach.DoubleSieve6Data225GeometryD6Part49B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part106
import Goldbach.DoubleSieve6Data225SamplesD6Part107

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk244 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 4277348366985323470000000⟩, ⟨0, 4277347461400503030000000⟩)
  | .score2 => (⟨0, 1677390845508226147400240⟩, ⟨0, 1677390490377066066587760⟩)
  | .score3 => (⟨1258043270356678269988164, 0⟩, ⟨1258043536705133562110036, 0⟩)
  | .score4 => (⟨1888063188110773442383530, 0⟩, ⟨1888063587844809223717970, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1677390490377066066587760, 0⟩, ⟨1677390845508226147400240, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨503217348400059180000000, 0⟩, ⟨503217454939449820000000, 0⟩)

def priceD6Chunk244_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk211 compactSamplesD6Chunk211_checked ⟨1, by decide⟩]

theorem priceD6Chunk244_ledger : (compactLinkedCheck geometryD6Chunk244 priceD6Chunk244_scores priceD6Chunk244 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk244) 146932807680000000000000 7285746771000) = true := by decide +kernel

theorem priceD6Chunk244_checked : compactChargeCheck geometryD6Chunk244 priceD6Chunk244 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk244_ledger).1

theorem priceD6Chunk244_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk244) 146932807680000000000000 7285746771000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk244_ledger).2

def priceD6Chunk245 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2207711931530974210000000⟩, ⟨0, 2207711254963865470000000⟩)
  | .score2 => (⟨0, 922047250195457725997732⟩, ⟨0, 922046967299998647240424⟩)
  | .score3 => (⟨902578686137179094379636, 0⟩, ⟨902578964215584015153548, 0⟩)
  | .score4 => (⟨1034940334323310487388486, 0⟩, ⟨1034940652395495926735498, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨922046967299998647240424, 0⟩, ⟨922047250195457725997732, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨259730735878101820000000, 0⟩, ⟨259730815474232260000000, 0⟩)

def priceD6Chunk245_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk212 compactSamplesD6Chunk212_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk212 compactSamplesD6Chunk212_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk213 compactSamplesD6Chunk213_checked ⟨0, by decide⟩]

theorem priceD6Chunk245_ledger : (compactLinkedCheck geometryD6Chunk245 priceD6Chunk245_scores priceD6Chunk245 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk245) 146932807680000000000000 3837286828800) = true := by decide +kernel

theorem priceD6Chunk245_checked : compactChargeCheck geometryD6Chunk245 priceD6Chunk245 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk245_ledger).1

theorem priceD6Chunk245_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk245) 146932807680000000000000 3837286828800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk245_ledger).2

end Goldbach.DS6.Finite
