import Goldbach.DoubleSieve6Data225GeometryD6Part03
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part08
import Goldbach.DoubleSieve6Data225SamplesD6Part09

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk011 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 590769523176547756385752⟩, ⟨0, 590769094531185252606620⟩)
  | .score3 => (⟨533896802597999070000000, 0⟩, ⟨533897086410323730000000, 0⟩)
  | .score4 => (⟨1110391985986820435743042, 0⟩, ⟨1110392830014433008618380, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨590769094531185252606620, 0⟩, ⟨590769523176547756385752, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨94945057803187700000000, 0⟩, ⟨94945126692638920000000, 0⟩)

def priceD6Chunk011_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk015 compactSamplesD6Chunk015_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk016 compactSamplesD6Chunk016_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk016 compactSamplesD6Chunk016_checked ⟨1, by decide⟩]

theorem priceD6Chunk011_ledger : (compactLinkedCheck geometryD6Chunk011 priceD6Chunk011_scores priceD6Chunk011 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk011) 146932807680000000000000 1211529483360) = true := by decide +kernel

theorem priceD6Chunk011_checked : compactChargeCheck geometryD6Chunk011 priceD6Chunk011 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk011_ledger).1

theorem priceD6Chunk011_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk011) 146932807680000000000000 1211529483360 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk011_ledger).2

def priceD6Chunk012 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 220328031435305072049048⟩, ⟨0, 220327820592639686202728⟩)
  | .score3 => (⟨212459025248291280000000, 0⟩, ⟨212459228560914480000000, 0⟩)
  | .score4 => (⟨409180208398039203783196, 0⟩, ⟨409180599962960645486436, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨220327820592639686202728, 0⟩, ⟨220328031435305072049048, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨35409837541381880000000, 0⟩, ⟨35409871426819080000000, 0⟩)

def priceD6Chunk012_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk017 compactSamplesD6Chunk017_checked ⟨0, by decide⟩]

theorem priceD6Chunk012_ledger : (compactLinkedCheck geometryD6Chunk012 priceD6Chunk012_scores priceD6Chunk012 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk012) 146932807680000000000000 451883549700) = true := by decide +kernel

theorem priceD6Chunk012_checked : compactChargeCheck geometryD6Chunk012 priceD6Chunk012 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk012_ledger).1

theorem priceD6Chunk012_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk012) 146932807680000000000000 451883549700 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk012_ledger).2

def priceD6Chunk013 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 253569020043881659961152⟩, ⟨0, 253568653679649834152844⟩)
  | .score3 => (⟨145419520166818170000000, 0⟩, ⟨145419732678589020000000, 0⟩)
  | .score4 => (⟨507614358088479347818266, 0⟩, ⟨507615090615489483686864, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨253568653679649834152844, 0⟩, ⟨253569020043881659961152, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨40752115680316740000000, 0⟩, ⟨40752174560297920000000, 0⟩)

def priceD6Chunk013_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk017 compactSamplesD6Chunk017_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk018 compactSamplesD6Chunk018_checked ⟨0, by decide⟩]

theorem priceD6Chunk013_ledger : (compactLinkedCheck geometryD6Chunk013 priceD6Chunk013_scores priceD6Chunk013 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk013) 146932807680000000000000 514506732420) = true := by decide +kernel

theorem priceD6Chunk013_checked : compactChargeCheck geometryD6Chunk013 priceD6Chunk013 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk013_ledger).1

theorem priceD6Chunk013_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk013) 146932807680000000000000 514506732420 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk013_ledger).2

def priceD6Chunk014 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 215508400593086145417768⟩, ⟨0, 215508353086149002269292⟩)
  | .score3 => (⟨311717520554533380000000, 0⟩, ⟨311717589269942520000000, 0⟩)
  | .score4 => (⟨361746121804372321408210, 0⟩, ⟨361746201548150343173340, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨215508353086149002269292, 0⟩, ⟨215508400593086145417768, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨34635280061614820000000, 0⟩, ⟨34635287696660280000000, 0⟩)

def priceD6Chunk014_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk018 compactSamplesD6Chunk018_checked ⟨1, by decide⟩]

theorem priceD6Chunk014_ledger : (compactLinkedCheck geometryD6Chunk014 priceD6Chunk014_scores priceD6Chunk014 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk014) 146932807680000000000000 451883549700) = true := by decide +kernel

theorem priceD6Chunk014_checked : compactChargeCheck geometryD6Chunk014 priceD6Chunk014 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk014_ledger).1

theorem priceD6Chunk014_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk014) 146932807680000000000000 451883549700 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk014_ledger).2

end Goldbach.DS6.Finite
