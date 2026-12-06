import Goldbach.DoubleSieve6Data225GeometryD5Part01B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD5Part02
import Goldbach.DoubleSieve6Data225SamplesD5Part03
import Goldbach.DoubleSieve6Data225SamplesD5Part04

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD5Chunk004 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1682862613143533480000000⟩, ⟨0, 1682860588391982730000000⟩)
  | .score2 => (⟨1744805775004957420546086, 0⟩, ⟨1744807206100416090308684, 0⟩)
  | .score3 => (⟨3315891356532940350000000, 0⟩, ⟨3315894674273768860000000, 0⟩)
  | .score4 => (⟨4227140518509706421218710, 0⟩, ⟨4227144051725792939193180, 0⟩)
  | .residual1 => (⟨623785646935789300000000, 0⟩, ⟨623786026162082990000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨322613966890279300000000, 0⟩, ⟨322614079152982000000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3724762727459796300000000, 0⟩, ⟨3724765927690659620000000, 0⟩)

def priceD5Chunk004_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk008 compactSamplesD5Chunk008_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk008 compactSamplesD5Chunk008_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk009 compactSamplesD5Chunk009_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk009 compactSamplesD5Chunk009_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk009 compactSamplesD5Chunk009_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk010 compactSamplesD5Chunk010_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk010 compactSamplesD5Chunk010_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk010 compactSamplesD5Chunk010_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk011 compactSamplesD5Chunk011_checked ⟨0, by decide⟩]

theorem priceD5Chunk004_ledger : (compactLinkedCheck geometryD5Chunk004 priceD5Chunk004_scores priceD5Chunk004 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk004) 18139852800000000 86193556) = true := by decide +kernel

theorem priceD5Chunk004_checked : compactChargeCheck geometryD5Chunk004 priceD5Chunk004 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk004_ledger).1

theorem priceD5Chunk004_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk004) 18139852800000000 86193556 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk004_ledger).2

def priceD5Chunk005 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨66504904022534709680000000, 0⟩, ⟨66504957566168687750000000, 0⟩)
  | .score2 => (⟨7167615132430403770024616, 0⟩, ⟨7167620827971185045260836, 0⟩)
  | .score3 => (⟨39468576599708251940000000, 0⟩, ⟨39468607876768771720000000, 0⟩)
  | .score4 => (⟨36848901241935941422621320, 0⟩, ⟨36848933167424305118800068, 0⟩)
  | .residual1 => (⟨66504904022534709680000000, 0⟩, ⟨66504957566168687750000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨27036327422826457740000000, 0⟩, ⟨27036349689399916030000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨21818442434089429400000000, 0⟩, ⟨21818461337351306060000000, 0⟩)

def priceD5Chunk005_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk011 compactSamplesD5Chunk011_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk011 compactSamplesD5Chunk011_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk012 compactSamplesD5Chunk012_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk012 compactSamplesD5Chunk012_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk012 compactSamplesD5Chunk012_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk013 compactSamplesD5Chunk013_checked ⟨0, by decide⟩]

theorem priceD5Chunk005_ledger : (compactLinkedCheck geometryD5Chunk005 priceD5Chunk005_scores priceD5Chunk005 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk005) 18139852800000000 397690154) = true := by decide +kernel

theorem priceD5Chunk005_checked : compactChargeCheck geometryD5Chunk005 priceD5Chunk005 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk005_ledger).1

theorem priceD5Chunk005_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk005) 18139852800000000 397690154 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk005_ledger).2

end Goldbach.DS6.Finite
