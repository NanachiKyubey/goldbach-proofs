import Goldbach.DoubleSieve6Data225GeometryD7Part03
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part08
import Goldbach.DoubleSieve6Data225SamplesD7Part09
import Goldbach.DoubleSieve6Data225SamplesD7Part10

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk011 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 3778988900960296920960⟩, ⟨0, 3778988329810882544580⟩)
  | .score3 => (⟨3644025645197400000000, 0⟩, ⟨3644026195948800000000, 0⟩)
  | .score4 => (⟨12632619783040385567084, 0⟩, ⟨12632621692311534727808, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3778988329810882544580, 0⟩, ⟨3778988900960296920960, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨242935043013160000000, 0⟩, ⟨242935079729920000000, 0⟩)

def priceD7Chunk011_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk016 compactSamplesD7Chunk016_checked ⟨0, by decide⟩]

theorem priceD7Chunk011_ledger : (compactLinkedCheck geometryD7Chunk011 priceD7Chunk011_scores priceD7Chunk011 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk011) 9330821018910720000000000000000 13609957600083600) = true := by decide +kernel

theorem priceD7Chunk011_checked : compactChargeCheck geometryD7Chunk011 priceD7Chunk011 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk011_ledger).1

theorem priceD7Chunk011_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk011) 9330821018910720000000000000000 13609957600083600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk011_ledger).2

def priceD7Chunk012 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 590806450951720000000⟩, ⟨0, 590806300046160000000⟩)
  | .score2 => (⟨0, 1437305293991373267310⟩, ⟨0, 1437304925212906298250⟩)
  | .score3 => (⟨373162071662880000000, 0⟩, ⟨373162168575510000000, 0⟩)
  | .score4 => (⟨2764079207713298001974, 0⟩, ⟨2764079919264113772446, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1437304925212906298250, 0⟩, ⟨1437305293991373267310, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨54417786446500000000, 0⟩, ⟨54417800452620000000, 0⟩)

def priceD7Chunk012_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk017 compactSamplesD7Chunk017_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk018 compactSamplesD7Chunk018_checked ⟨0, by decide⟩]

theorem priceD7Chunk012_ledger : (compactLinkedCheck geometryD7Chunk012 priceD7Chunk012_scores priceD7Chunk012 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk012) 9330821018910720000000000000000 3072033034076160) = true := by decide +kernel

theorem priceD7Chunk012_checked : compactChargeCheck geometryD7Chunk012 priceD7Chunk012 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk012_ledger).1

theorem priceD7Chunk012_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk012) 9330821018910720000000000000000 3072033034076160 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk012_ledger).2

def priceD7Chunk013 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 809937036876640000000⟩, ⟨0, 809936917420320000000⟩)
  | .score2 => (⟨0, 2384814096746006973790⟩, ⟨0, 2384813745013584685770⟩)
  | .score3 => (⟨911179032097860000000, 0⟩, ⟨911179166486220000000, 0⟩)
  | .score4 => (⟨5174595958861540839294, 0⟩, ⟨5174596722054546908538, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2384813745013584685770, 0⟩, ⟨2384814096746006973790, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨101242114677540000000, 0⟩, ⟨101242129609580000000, 0⟩)

def priceD7Chunk013_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk019 compactSamplesD7Chunk019_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk020 compactSamplesD7Chunk020_checked ⟨0, by decide⟩]

theorem priceD7Chunk013_ledger : (compactLinkedCheck geometryD7Chunk013 priceD7Chunk013_scores priceD7Chunk013 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk013) 9330821018910720000000000000000 5705204206141440) = true := by decide +kernel

theorem priceD7Chunk013_checked : compactChargeCheck geometryD7Chunk013 priceD7Chunk013 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk013_ledger).1

theorem priceD7Chunk013_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk013) 9330821018910720000000000000000 5705204206141440 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk013_ledger).2

end Goldbach.DS6.Finite
