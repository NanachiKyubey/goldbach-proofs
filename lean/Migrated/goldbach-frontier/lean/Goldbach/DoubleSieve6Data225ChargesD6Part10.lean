import Goldbach.DoubleSieve6Data225GeometryD6Part10
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part23
import Goldbach.DoubleSieve6Data225SamplesD6Part24

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk046 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 276058343730278720000000⟩, ⟨0, 276057974987855440000000⟩)
  | .score2 => (⟨0, 398750832054055901945616⟩, ⟨0, 398750299426256612568132⟩)
  | .score3 => (⟨345072468734819300000000, 0⟩, ⟨345072929662848400000000, 0⟩)
  | .score4 => (⟨460096440941109074763040, 0⟩, ⟨460097055511568713147520, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨398750299426256612568132, 0⟩, ⟨398750832054055901945616, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨69014493746963860000000, 0⟩, ⟨69014585932569680000000, 0⟩)

def priceD6Chunk046_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk046 compactSamplesD6Chunk046_checked ⟨0, by decide⟩]

theorem priceD6Chunk046_ledger : (compactLinkedCheck geometryD6Chunk046 priceD6Chunk046_scores priceD6Chunk046 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk046) 146932807680000000000000 942459688800) = true := by decide +kernel

theorem priceD6Chunk046_checked : compactChargeCheck geometryD6Chunk046 priceD6Chunk046 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk046_ledger).1

theorem priceD6Chunk046_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk046) 146932807680000000000000 942459688800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk046_ledger).2

def priceD6Chunk047 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 65234502275892320000000⟩, ⟨0, 65234496188458240000000⟩)
  | .score2 => (⟨0, 97851727320037569643072⟩, ⟨0, 97851718188888884616704⟩)
  | .score3 => (⟨106006056306244640000000, 0⟩, ⟨106006066198325020000000, 0⟩)
  | .score4 => (⟨105099978509710239852608, 0⟩, ⟨105099988317238899826744, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨97851718188888884616704, 0⟩, ⟨97851727320037569643072, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨16308624047114560000000, 0⟩, ⟨16308625568973080000000, 0⟩)

def priceD6Chunk047_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk046 compactSamplesD6Chunk046_checked ⟨1, by decide⟩]

theorem priceD6Chunk047_ledger : (compactLinkedCheck geometryD6Chunk047 priceD6Chunk047_scores priceD6Chunk047 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk047) 146932807680000000000000 225553507200) = true := by decide +kernel

theorem priceD6Chunk047_checked : compactChargeCheck geometryD6Chunk047 priceD6Chunk047 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk047_ledger).1

theorem priceD6Chunk047_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk047) 146932807680000000000000 225553507200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk047_ledger).2

def priceD6Chunk048 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 125336692426440160000000⟩, ⟨0, 125336624885179200000000⟩)
  | .score2 => (⟨0, 194968137387914987054824⟩, ⟨0, 194968032323758663232880⟩)
  | .score3 => (⟨250673249770358400000000, 0⟩, ⟨250673384852880320000000, 0⟩)
  | .score4 => (⟨194968000989602441938080, 0⟩, ⟨194968106053741880444784, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨194968032323758663232880, 0⟩, ⟨194968137387914987054824, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨31334156221294800, 0⟩, ⟨31334173106610040, 0⟩)
  | .rough => (⟨31334156221294800000000, 0⟩, ⟨31334173106610040000000, 0⟩)

def priceD6Chunk048_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk047 compactSamplesD6Chunk047_checked ⟨0, by decide⟩]

theorem priceD6Chunk048_ledger : (compactLinkedCheck geometryD6Chunk048 priceD6Chunk048_scores priceD6Chunk048 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk048) 146932807680000000000000 440320860000) = true := by decide +kernel

theorem priceD6Chunk048_checked : compactChargeCheck geometryD6Chunk048 priceD6Chunk048 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk048_ledger).1

theorem priceD6Chunk048_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk048) 146932807680000000000000 440320860000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk048_ledger).2

def priceD6Chunk049 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1203021682448497920000000⟩, ⟨0, 1203021434953629090000000⟩)
  | .score2 => (⟨0, 1485211537780773869655040⟩, ⟨0, 1485211232231638645659080⟩)
  | .score3 => (⟨802014289969086060000000, 0⟩, ⟨802014454965665280000000, 0⟩)
  | .score4 => (⟨1841661724790278461782124, 0⟩, ⟨1841662103671164340403712, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1485211232231638645659080, 0⟩, ⟨1485211537780773869655040, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨267338096656362020000000, 0⟩, ⟨267338151655221760000000, 0⟩)

def priceD6Chunk049_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk047 compactSamplesD6Chunk047_checked ⟨1, by decide⟩]

theorem priceD6Chunk049_ledger : (compactLinkedCheck geometryD6Chunk049 priceD6Chunk049_scores priceD6Chunk049 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk049) 146932807680000000000000 3624763023000) = true := by decide +kernel

theorem priceD6Chunk049_checked : compactChargeCheck geometryD6Chunk049 priceD6Chunk049 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk049_ledger).1

theorem priceD6Chunk049_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk049) 146932807680000000000000 3624763023000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk049_ledger).2

def priceD6Chunk050 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 800759215479600270000000⟩, ⟨0, 800759090653743780000000⟩)
  | .score2 => (⟨0, 1028135008250823561226572⟩, ⟨0, 1028134847980631833996008⟩)
  | .score3 => (⟨800759090653743780000000, 0⟩, ⟨800759215479600270000000, 0⟩)
  | .score4 => (⟨1186309289407566694077760, 0⟩, ⟨1186309474334687523199840, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1028134847980631833996008, 0⟩, ⟨1028135008250823561226572, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨177946464589720840000000, 0⟩, ⟨177946492328800060000000, 0⟩)

def priceD6Chunk050_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk048 compactSamplesD6Chunk048_checked ⟨0, by decide⟩]

theorem priceD6Chunk050_ledger : (compactLinkedCheck geometryD6Chunk050 priceD6Chunk050_scores priceD6Chunk050 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk050) 146932807680000000000000 2436640147800) = true := by decide +kernel

theorem priceD6Chunk050_checked : compactChargeCheck geometryD6Chunk050 priceD6Chunk050 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk050_ledger).1

theorem priceD6Chunk050_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk050) 146932807680000000000000 2436640147800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk050_ledger).2

end Goldbach.DS6.Finite
