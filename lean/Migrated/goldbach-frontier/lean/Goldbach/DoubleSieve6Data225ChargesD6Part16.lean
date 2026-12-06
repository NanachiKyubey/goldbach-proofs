import Goldbach.DoubleSieve6Data225GeometryD6Part16
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part33
import Goldbach.DoubleSieve6Data225SamplesD6Part34

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk076 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1689374785051251360000000⟩, ⟨0, 1689373529614542720000000⟩)
  | .score2 => (⟨0, 1001110573904265913863096⟩, ⟨0, 1001109829942076464620192⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨2064789099925388722263872, 0⟩, ⟨2064790634347460694429936, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1001109829942076464620192, 0⟩, ⟨1001110573904265913863096, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨281562254935757120000000, 0⟩, ⟨281562464175208560000000, 0⟩)

def priceD6Chunk076_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk065 compactSamplesD6Chunk065_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk065 compactSamplesD6Chunk065_checked ⟨1, by decide⟩]

theorem priceD6Chunk076_ledger : (compactLinkedCheck geometryD6Chunk076 priceD6Chunk076_scores priceD6Chunk076 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk076) 146932807680000000000000 3781431477000) = true := by decide +kernel

theorem priceD6Chunk076_checked : compactChargeCheck geometryD6Chunk076 priceD6Chunk076 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk076_ledger).1

theorem priceD6Chunk076_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk076) 146932807680000000000000 3781431477000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk076_ledger).2

def priceD6Chunk077 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 4323515365293062160000000⟩, ⟨0, 4323513744156854280000000⟩)
  | .score2 => (⟨0, 2562082130580124144090476⟩, ⟨0, 2562081169907209046392758⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨5284292606591005115210828, 0⟩, ⟨5284294587978965117605016, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2562081169907209046392758, 0⟩, ⟨2562082130580124144090476, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨720585624026142380000000, 0⟩, ⟨720585894215510360000000, 0⟩)

def priceD6Chunk077_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk066 compactSamplesD6Chunk066_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk066 compactSamplesD6Chunk066_checked ⟨1, by decide⟩]

theorem priceD6Chunk077_ledger : (compactLinkedCheck geometryD6Chunk077 priceD6Chunk077_scores priceD6Chunk077 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk077) 146932807680000000000000 9637308592200) = true := by decide +kernel

theorem priceD6Chunk077_checked : compactChargeCheck geometryD6Chunk077 priceD6Chunk077 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk077_ledger).1

theorem priceD6Chunk077_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk077) 146932807680000000000000 9637308592200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk077_ledger).2

def priceD6Chunk078 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 13976800615295458800000000⟩, ⟨0, 13976794765042501920000000⟩)
  | .score2 => (⟨0, 8282545122099381874620180⟩, ⟨0, 8282541655284234062652312⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨17082742790067664938415792, 0⟩, ⟨17082749940374169343179880, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨8282541655284234062652312, 0⟩, ⟨8282545122099381874620180, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨2329465794173750320000000, 0⟩, ⟨2329466769215909800000000, 0⟩)

def priceD6Chunk078_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk067 compactSamplesD6Chunk067_checked ⟨0, by decide⟩]

theorem priceD6Chunk078_ledger : (compactLinkedCheck geometryD6Chunk078 priceD6Chunk078_scores priceD6Chunk078 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk078) 146932807680000000000000 30834987445800) = true := by decide +kernel

theorem priceD6Chunk078_checked : compactChargeCheck geometryD6Chunk078 priceD6Chunk078 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk078_ledger).1

theorem priceD6Chunk078_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk078) 146932807680000000000000 30834987445800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk078_ledger).2

def priceD6Chunk079 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 338829465837237480000000⟩, ⟨0, 338829283669589160000000⟩)
  | .score2 => (⟨0, 279668689081871969384568⟩, ⟨0, 279668538721314416060856⟩)
  | .score3 => (⟨96808366762739760000000, 0⟩, ⟨96808418810639280000000, 0⟩)
  | .score4 => (⟨322694426797976849680320, 0⟩, ⟨322694600290905852480960, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨279668538721314416060856, 0⟩, ⟨279668689081871969384568, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨48404183381369880000000, 0⟩, ⟨48404209405319640000000, 0⟩)

def priceD6Chunk079_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk067 compactSamplesD6Chunk067_checked ⟨1, by decide⟩]

theorem priceD6Chunk079_ledger : (compactLinkedCheck geometryD6Chunk079 priceD6Chunk079_scores priceD6Chunk079 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk079) 146932807680000000000000 692479368000) = true := by decide +kernel

theorem priceD6Chunk079_checked : compactChargeCheck geometryD6Chunk079 priceD6Chunk079 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk079_ledger).1

theorem priceD6Chunk079_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk079) 146932807680000000000000 692479368000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk079_ledger).2

end Goldbach.DS6.Finite
