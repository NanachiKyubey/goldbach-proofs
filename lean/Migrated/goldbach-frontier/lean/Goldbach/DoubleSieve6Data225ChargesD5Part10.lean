import Goldbach.DoubleSieve6Data225GeometryD5Part10
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD5Part19
import Goldbach.DoubleSieve6Data225SamplesD5Part20

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD5Chunk046 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨229804585308746117540000000, 0⟩, ⟨229804733836985776520000000, 0⟩)
  | .score2 => (⟨234055924837503887466839710, 0⟩, ⟨234056078623608915732009780, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨66712405866677460950206978, 0⟩, ⟨66712449927208182179397556, 0⟩)
  | .residual1 => (⟨230513041580839710540000000, 0⟩, ⟨230513190036046573440000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨230513041580839710540000000, 0⟩, ⟨230513190036046573440000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨137563507579955724380000000, 0⟩, ⟨137563598249718590480000000, 0⟩)

def priceD5Chunk046_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk073 compactSamplesD5Chunk073_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk073 compactSamplesD5Chunk073_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk073 compactSamplesD5Chunk073_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk074 compactSamplesD5Chunk074_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk074 compactSamplesD5Chunk074_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk074 compactSamplesD5Chunk074_checked ⟨2, by decide⟩]

theorem priceD5Chunk046_ledger : (compactLinkedCheck geometryD5Chunk046 priceD5Chunk046_scores priceD5Chunk046 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk046) 18139852800000000 3778475604) = true := by decide +kernel

theorem priceD5Chunk046_checked : compactChargeCheck geometryD5Chunk046 priceD5Chunk046 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk046_ledger).1

theorem priceD5Chunk046_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk046) 18139852800000000 3778475604 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk046_ledger).2

def priceD5Chunk047 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨87856994007470814040000000, 0⟩, ⟨87857062091195625460000000, 0⟩)
  | .score2 => (⟨49951187879280114805412688, 0⟩, ⟨49951228525248221443126408, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨10463097080251623708604378, 0⟩, ⟨10463105795418716669388084, 0⟩)
  | .residual1 => (⟨87856994007470814040000000, 0⟩, ⟨87857062091195625460000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨87856994007470814040000000, 0⟩, ⟨87857062091195625460000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨35663703730389368220000000, 0⟩, ⟨35663733299072176680000000, 0⟩)

def priceD5Chunk047_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk075 compactSamplesD5Chunk075_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk075 compactSamplesD5Chunk075_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk075 compactSamplesD5Chunk075_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk076 compactSamplesD5Chunk076_checked ⟨0, by decide⟩]

theorem priceD5Chunk047_ledger : (compactLinkedCheck geometryD5Chunk047 priceD5Chunk047_scores priceD5Chunk047 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk047) 18139852800000000 944866068) = true := by decide +kernel

theorem priceD5Chunk047_checked : compactChargeCheck geometryD5Chunk047 priceD5Chunk047 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk047_ledger).1

theorem priceD5Chunk047_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk047) 18139852800000000 944866068 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk047_ledger).2

def priceD5Chunk048 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 181324447788041496440000000⟩, ⟨0, 181324304695098268500000000⟩)
  | .score2 => (⟨110110126440527819867572916, 0⟩, ⟨110110206169255891398897400, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨46267008797223852906993692, 0⟩, ⟨46267042558934475691194488, 0⟩)
  | .residual1 => (⟨1578365704277412700000000, 0⟩, ⟨1578367745685483900000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨1578365704277412700000000, 0⟩, ⟨1578367745685483900000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨141193768228197079000000000, 0⟩, ⟨141193871302366971760000000, 0⟩)

def priceD5Chunk048_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk076 compactSamplesD5Chunk076_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk076 compactSamplesD5Chunk076_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk077 compactSamplesD5Chunk077_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk077 compactSamplesD5Chunk077_checked ⟨1, by decide⟩]

theorem priceD5Chunk048_ledger : (compactLinkedCheck geometryD5Chunk048 priceD5Chunk048_scores priceD5Chunk048 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk048) 18139852800000000 3704258400) = true := by decide +kernel

theorem priceD5Chunk048_checked : compactChargeCheck geometryD5Chunk048 priceD5Chunk048 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk048_ledger).1

theorem priceD5Chunk048_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk048) 18139852800000000 3704258400 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk048_ledger).2

end Goldbach.DS6.Finite
