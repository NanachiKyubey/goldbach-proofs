import Goldbach.DoubleSieve6Data225GeometryD6Part42
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part85
import Goldbach.DoubleSieve6Data225SamplesD6Part86

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk206 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 496558332341368840000000⟩, ⟨0, 496557858106499980000000⟩)
  | .score2 => (⟨0, 255538713089340065329328⟩, ⟨0, 255538469038721643191816⟩)
  | .score3 => (⟨87115410218278185217544, 0⟩, ⟨87115493417374657253552, 0⟩)
  | .score4 => (⟨267153851143977269423980, 0⟩, ⟨267154106287802896960840, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨255538469038721643191816, 0⟩, ⟨255538713089340065329328, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨52269248221736840000000, 0⟩, ⟨52269298141196720000000, 0⟩)

def priceD6Chunk206_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk169 compactSamplesD6Chunk169_checked ⟨1, by decide⟩]

theorem priceD6Chunk206_ledger : (compactLinkedCheck geometryD6Chunk206 priceD6Chunk206_scores priceD6Chunk206 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk206) 146932807680000000000000 792815688000) = true := by decide +kernel

theorem priceD6Chunk206_checked : compactChargeCheck geometryD6Chunk206 priceD6Chunk206 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk206_ledger).1

theorem priceD6Chunk206_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk206) 146932807680000000000000 792815688000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk206_ledger).2

def priceD6Chunk207 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1937133491553223500000000⟩, ⟨0, 1937133170579873600000000⟩)
  | .score2 => (⟨0, 996838288542160430672720⟩, ⟨0, 996838123391598628763172⟩)
  | .score3 => (⟨407639411893039402526668, 0⟩, ⟨407639479361844718158180, 0⟩)
  | .score4 => (⟨996880264605782748109430, 0⟩, ⟨996880429781089262796800, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨996838123391598628763172, 0⟩, ⟨996838288542160430672720, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨20370904191656840, 0⟩, ⟨20370907558600900, 0⟩)
  | .rough => (⟨203898769153815780000000, 0⟩, ⟨203898802934622800000000, 0⟩)

def priceD6Chunk207_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk170 compactSamplesD6Chunk170_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk170 compactSamplesD6Chunk170_checked ⟨1, by decide⟩]

theorem priceD6Chunk207_ledger : (compactLinkedCheck geometryD6Chunk207 priceD6Chunk207_scores priceD6Chunk207 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk207) 146932807680000000000000 3079031659200) = true := by decide +kernel

theorem priceD6Chunk207_checked : compactChargeCheck geometryD6Chunk207 priceD6Chunk207 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk207_ledger).1

theorem priceD6Chunk207_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk207) 146932807680000000000000 3079031659200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk207_ledger).2

def priceD6Chunk208 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 56337371414343600000000⟩, ⟨0, 56337363621530600000000⟩)
  | .score2 => (⟨0, 27542706525670460531064⟩, ⟨0, 27542702715851931905444⟩)
  | .score3 => (⟨4694780114003004594898, 0⟩, ⟨4694780763404061952188, 0⟩)
  | .score4 => (⟨30046584729713595150002, 0⟩, ⟨30046588885879255657212, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨27542702715851931905444, 0⟩, ⟨27542706525670460531064, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨5633736362153060000000, 0⟩, ⟨5633737141434360000000, 0⟩)

def priceD6Chunk208_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk171 compactSamplesD6Chunk171_checked ⟨0, by decide⟩]

theorem priceD6Chunk208_ledger : (compactLinkedCheck geometryD6Chunk208 priceD6Chunk208_scores priceD6Chunk208 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk208) 146932807680000000000000 86608872000) = true := by decide +kernel

theorem priceD6Chunk208_checked : compactChargeCheck geometryD6Chunk208 priceD6Chunk208 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk208_ledger).1

theorem priceD6Chunk208_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk208) 146932807680000000000000 86608872000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk208_ledger).2

def priceD6Chunk209 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 163158202368528600000000⟩, ⟨0, 163158129350564600000000⟩)
  | .score2 => (⟨0, 79766207976614962907964⟩, ⟨0, 79766172278954545582604⟩)
  | .score3 => (⟨8157906467528230000000, 0⟩, ⟨8157910118426430000000, 0⟩)
  | .score4 => (⟨90643378183023363073194, 0⟩, ⟨90643418748546830099154, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨79766172278954545582604, 0⟩, ⟨79766207976614962907964, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨16315812935056460000000, 0⟩, ⟨16315820236852860000000, 0⟩)

def priceD6Chunk209_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk171 compactSamplesD6Chunk171_checked ⟨1, by decide⟩]

theorem priceD6Chunk209_ledger : (compactLinkedCheck geometryD6Chunk209 priceD6Chunk209_scores priceD6Chunk209 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk209) 146932807680000000000000 251410219200) = true := by decide +kernel

theorem priceD6Chunk209_checked : compactChargeCheck geometryD6Chunk209 priceD6Chunk209 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk209_ledger).1

theorem priceD6Chunk209_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk209) 146932807680000000000000 251410219200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk209_ledger).2

end Goldbach.DS6.Finite
