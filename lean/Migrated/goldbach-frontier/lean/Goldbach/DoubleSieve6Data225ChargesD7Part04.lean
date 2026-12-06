import Goldbach.DoubleSieve6Data225GeometryD7Part04
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part12
import Goldbach.DoubleSieve6Data225SamplesD7Part13

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk016 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 516994146103280000000⟩, ⟨0, 516994004835440000000⟩)
  | .score2 => (⟨0, 2527526283081767563910⟩, ⟨0, 2527525592439172777430⟩)
  | .score3 => (⟨1550982014506320000000, 0⟩, ⟨1550982438309840000000, 0⟩)
  | .score4 => (⟨6663476984880186733130, 0⟩, ⟨6663478805665324934810, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2527525592439172777430, 0⟩, ⟨2527526283081767563910, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨129248501208860000000, 0⟩, ⟨129248536525820000000, 0⟩)

def priceD7Chunk016_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk024 compactSamplesD7Chunk024_checked ⟨0, by decide⟩]

theorem priceD7Chunk016_ledger : (compactLinkedCheck geometryD7Chunk016 priceD7Chunk016_scores priceD7Chunk016 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk016) 9330821018910720000000000000000 7262137305208800) = true := by decide +kernel

theorem priceD7Chunk016_checked : compactChargeCheck geometryD7Chunk016 priceD7Chunk016 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk016_ledger).1

theorem priceD7Chunk016_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk016) 9330821018910720000000000000000 7262137305208800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk016_ledger).2

def priceD7Chunk017 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 388369951368000000000⟩, ⟨0, 388369923090600000000⟩)
  | .score2 => (⟨0, 3409024146961734042000⟩, ⟨0, 3409023898749072187650⟩)
  | .score3 => (⟨2621496980861550000000, 0⟩, ⟨2621497171734000000000, 0⟩)
  | .score4 => (⟨10054463829725976426810, 0⟩, ⟨10054464561796300606800, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3409023898749072187650, 0⟩, ⟨3409024146961734042000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨194184961545300000000, 0⟩, ⟨194184975684000000000, 0⟩)

def priceD7Chunk017_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk025 compactSamplesD7Chunk025_checked ⟨0, by decide⟩]

theorem priceD7Chunk017_ledger : (compactLinkedCheck geometryD7Chunk017 priceD7Chunk017_scores priceD7Chunk017 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk017) 9330821018910720000000000000000 10893205957813200) = true := by decide +kernel

theorem priceD7Chunk017_checked : compactChargeCheck geometryD7Chunk017 priceD7Chunk017 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk017_ledger).1

theorem priceD7Chunk017_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk017) 9330821018910720000000000000000 10893205957813200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk017_ledger).2

def priceD7Chunk018 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 4032463370163689878830⟩, ⟨0, 4032463069851965257950⟩)
  | .score3 => (⟨3888447795388500000000, 0⟩, ⟨3888448084974900000000, 0⟩)
  | .score4 => (⟨13479949739125284438410, 0⟩, ⟨13479950743024609450234, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4032463069851965257950, 0⟩, ⟨4032463370163689878830, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨259229853025900000000, 0⟩, ⟨259229872331660000000, 0⟩)

def priceD7Chunk018_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk026 compactSamplesD7Chunk026_checked ⟨0, by decide⟩]

theorem priceD7Chunk018_ledger : (compactLinkedCheck geometryD7Chunk018 priceD7Chunk018_scores priceD7Chunk018 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk018) 9330821018910720000000000000000 14524274610417600) = true := by decide +kernel

theorem priceD7Chunk018_checked : compactChargeCheck geometryD7Chunk018 priceD7Chunk018 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk018_ledger).1

theorem priceD7Chunk018_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk018) 9330821018910720000000000000000 14524274610417600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk018_ledger).2

end Goldbach.DS6.Finite
