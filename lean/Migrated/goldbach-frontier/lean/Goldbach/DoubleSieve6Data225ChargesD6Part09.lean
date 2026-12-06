import Goldbach.DoubleSieve6Data225GeometryD6Part09
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part22
import Goldbach.DoubleSieve6Data225SamplesD6Part23

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk041 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 8463021686424330000000⟩, ⟨0, 8463021085155270000000⟩)
  | .score2 => (⟨0, 35105858583677470978132⟩, ⟨0, 35105856089524983461708⟩)
  | .score3 => (⟨59241147596086890000000, 0⟩, ⟨59241151804970310000000, 0⟩)
  | .score4 => (⟨35105850447510926691528, 0⟩, ⟨35105852941663013361912, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨35105856089524983461708, 0⟩, ⟨35105858583677470978132, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨5642014056770180, 0⟩, ⟨5642014457616220, 0⟩)
  | .rough => (⟨5642014056770180000000, 0⟩, ⟨5642014457616220000000, 0⟩)

def priceD6Chunk041_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk043 compactSamplesD6Chunk043_checked ⟨1, by decide⟩]

theorem priceD6Chunk041_ledger : (compactLinkedCheck geometryD6Chunk041 priceD6Chunk041_scores priceD6Chunk041 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk041) 146932807680000000000000 78243543600) = true := by decide +kernel

theorem priceD6Chunk041_checked : compactChargeCheck geometryD6Chunk041 priceD6Chunk041 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk041_ledger).1

theorem priceD6Chunk041_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk041) 146932807680000000000000 78243543600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk041_ledger).2

def priceD6Chunk042 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 263478888608539440000000⟩, ⟨0, 263478804976805100000000⟩)
  | .score2 => (⟨0, 507440683934956764397776⟩, ⟨0, 507440522866475352939540⟩)
  | .score3 => (⟨526957609953610200000000, 0⟩, ⟨526957777217078880000000, 0⟩)
  | .score4 => (⟨585508221300629131728800, 0⟩, ⟨585508407148853325742720, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨507440522866475352939540, 0⟩, ⟨507440683934956764397776, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨87826268325601700000000, 0⟩, ⟨87826296202846480000000, 0⟩)

def priceD6Chunk042_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk044 compactSamplesD6Chunk044_checked ⟨0, by decide⟩]

theorem priceD6Chunk042_ledger : (compactLinkedCheck geometryD6Chunk042 priceD6Chunk042_scores priceD6Chunk042 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk042) 146932807680000000000000 1192804166700) = true := by decide +kernel

theorem priceD6Chunk042_checked : compactChargeCheck geometryD6Chunk042 priceD6Chunk042 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk042_ledger).1

theorem priceD6Chunk042_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk042) 146932807680000000000000 1192804166700 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk042_ledger).2

def priceD6Chunk043 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 128493010643840940000000⟩, ⟨0, 128492979247488780000000⟩)
  | .score2 => (⟨0, 256985952758076203284832⟩, ⟨0, 256985889965388628005984⟩)
  | .score3 => (⟨321232448118721950000000, 0⟩, ⟨321232526609602350000000, 0⟩)
  | .score4 => (⟨276021842156349746287668, 0⟩, ⟨276021909600337822095764, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨256985889965388628005984, 0⟩, ⟨256985952758076203284832, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨42830993082496260000000, 0⟩, ⟨42831003547946980000000, 0⟩)

def priceD6Chunk043_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk044 compactSamplesD6Chunk044_checked ⟨1, by decide⟩]

theorem priceD6Chunk043_ledger : (compactLinkedCheck geometryD6Chunk043 priceD6Chunk043_scores priceD6Chunk043 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk043) 146932807680000000000000 588442551300) = true := by decide +kernel

theorem priceD6Chunk043_checked : compactChargeCheck geometryD6Chunk043 priceD6Chunk043 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk043_ledger).1

theorem priceD6Chunk043_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk043) 146932807680000000000000 588442551300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk043_ledger).2

def priceD6Chunk044 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 81570608569344420000000⟩, ⟨0, 81570589161902520000000⟩)
  | .score2 => (⟨0, 169183440331570459539684⟩, ⟨0, 169183400079108865045304⟩)
  | .score3 => (⟨244711767485707560000000, 0⟩, ⟨244711825708033260000000, 0⟩)
  | .score4 => (⟨169183372888912477744464, 0⟩, ⟨169183413141367603091544, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨169183400079108865045304, 0⟩, ⟨169183440331570459539684, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨27190196387300840, 0⟩, ⟨27190202856448140, 0⟩)
  | .rough => (⟨27190196387300840000000, 0⟩, ⟨27190202856448140000000, 0⟩)

def priceD6Chunk044_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk045 compactSamplesD6Chunk045_checked ⟨0, by decide⟩]

theorem priceD6Chunk044_ledger : (compactLinkedCheck geometryD6Chunk044 priceD6Chunk044_scores priceD6Chunk044 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk044) 146932807680000000000000 378808108200) = true := by decide +kernel

theorem priceD6Chunk044_checked : compactChargeCheck geometryD6Chunk044 priceD6Chunk044 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk044_ledger).1

theorem priceD6Chunk044_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk044) 146932807680000000000000 378808108200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk044_ledger).2

end Goldbach.DS6.Finite
