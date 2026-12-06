import Goldbach.DoubleSieve6Data225GeometryD6Part22
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part47
import Goldbach.DoubleSieve6Data225SamplesD6Part48

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk106 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 40277754831922149601500⟩, ⟨0, 40277752969685647535000⟩)
  | .score3 => (⟨41193168148874000000000, 0⟩, ⟨41193170053434600000000, 0⟩)
  | .score4 => (⟨66000584604421301455880, 0⟩, ⟨66000587655949471376052, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨40277752969685647535000, 0⟩, ⟨40277754831922149601500, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨8238633629774800000000, 0⟩, ⟨8238634010686920000000, 0⟩)

def priceD6Chunk106_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk094 compactSamplesD6Chunk094_checked ⟨0, by decide⟩]

theorem priceD6Chunk106_ledger : (compactLinkedCheck geometryD6Chunk106 priceD6Chunk106_scores priceD6Chunk106 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk106) 146932807680000000000000 105923387070) = true := by decide +kernel

theorem priceD6Chunk106_checked : compactChargeCheck geometryD6Chunk106 priceD6Chunk106 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk106_ledger).1

theorem priceD6Chunk106_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk106) 146932807680000000000000 105923387070 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk106_ledger).2

def priceD6Chunk107 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 26097762456956440964000⟩, ⟨0, 26097760036594959678000⟩)
  | .score3 => (⟨40038162049070810000000, 0⟩, ⟨40038165762145740000000, 0⟩)
  | .score4 => (⟨41125760544238362303156, 0⟩, ⟨41125764358104422851992, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨26097760036594959678000, 0⟩, ⟨26097762456956440964000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨5338179705831840000000, 0⟩, ⟨5338180200905920000000, 0⟩)

def priceD6Chunk107_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk094 compactSamplesD6Chunk094_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk095 compactSamplesD6Chunk095_checked ⟨0, by decide⟩]

theorem priceD6Chunk107_ledger : (compactLinkedCheck geometryD6Chunk107 priceD6Chunk107_scores priceD6Chunk107 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk107) 146932807680000000000000 70663421070) = true := by decide +kernel

theorem priceD6Chunk107_checked : compactChargeCheck geometryD6Chunk107 priceD6Chunk107 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk107_ledger).1

theorem priceD6Chunk107_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk107) 146932807680000000000000 70663421070 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk107_ledger).2

end Goldbach.DS6.Finite
