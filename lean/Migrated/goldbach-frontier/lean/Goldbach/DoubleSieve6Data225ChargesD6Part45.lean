import Goldbach.DoubleSieve6Data225GeometryD6Part45
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part95
import Goldbach.DoubleSieve6Data225SamplesD6Part96

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk221 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 220371884718752480000000⟩, ⟨0, 220371873500088100000000⟩)
  | .score2 => (⟨0, 90947086450376218134464⟩, ⟨0, 90947081820453301571080⟩)
  | .score3 => (⟨62963386132257357140340, 0⟩, ⟨62963389337589716607072, 0⟩)
  | .score4 => (⟨102502888604167357051770, 0⟩, ⟨102502893822371871840816, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨90947081820453301571080, 0⟩, ⟨90947086450376218134464, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨31481696214298300000000, 0⟩, ⟨31481697816964640000000, 0⟩)

def priceD6Chunk221_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk190 compactSamplesD6Chunk190_checked ⟨0, by decide⟩]

theorem priceD6Chunk221_ledger : (compactLinkedCheck geometryD6Chunk221 priceD6Chunk221_scores priceD6Chunk221 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk221) 146932807680000000000000 440492810850) = true := by decide +kernel

theorem priceD6Chunk221_checked : compactChargeCheck geometryD6Chunk221 priceD6Chunk221 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk221_ledger).1

theorem priceD6Chunk221_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk221) 146932807680000000000000 440492810850 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk221_ledger).2

def priceD6Chunk222 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 902272028872943540000000⟩, ⟨0, 902271816383284620000000⟩)
  | .score2 => (⟨0, 372366068005412652600872⟩, ⟨0, 372365980311306826569816⟩)
  | .score3 => (⟨257791921758886566191868, 0⟩, ⟨257791982470211615058756, 0⟩)
  | .score4 => (⟨372417242240074774040298, 0⟩, ⟨372417329946253048264566, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨372365980311306826569816, 0⟩, ⟨372366068005412652600872, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨128895973769040660000000, 0⟩, ⟨128896004124706220000000, 0⟩)

def priceD6Chunk222_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk190 compactSamplesD6Chunk190_checked ⟨1, by decide⟩]

theorem priceD6Chunk222_ledger : (compactLinkedCheck geometryD6Chunk222 priceD6Chunk222_scores priceD6Chunk222 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk222) 146932807680000000000000 1771495143750) = true := by decide +kernel

theorem priceD6Chunk222_checked : compactChargeCheck geometryD6Chunk222 priceD6Chunk222 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk222_ledger).1

theorem priceD6Chunk222_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk222) 146932807680000000000000 1771495143750 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk222_ledger).2

def priceD6Chunk223 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 562111539845006620000000⟩, ⟨0, 562111500719870920000000⟩)
  | .score2 => (⟨0, 249827245757841510935268⟩, ⟨0, 249827228368899639135288⟩)
  | .score3 => (⟨240904912819616088003688, 0⟩, ⟨240904929587530270142668, 0⟩)
  | .score4 => (⟨258759768538861783549168, 0⟩, ⟨258759786527274949636558, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨249827228368899639135288, 0⟩, ⟨249827245757841510935268, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨80301642959981560000000, 0⟩, ⟨80301648549286660000000, 0⟩)

def priceD6Chunk223_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk191 compactSamplesD6Chunk191_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk191 compactSamplesD6Chunk191_checked ⟨1, by decide⟩]

theorem priceD6Chunk223_ledger : (compactLinkedCheck geometryD6Chunk223 priceD6Chunk223_scores priceD6Chunk223 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk223) 146932807680000000000000 1123372103400) = true := by decide +kernel

theorem priceD6Chunk223_checked : compactChargeCheck geometryD6Chunk223 priceD6Chunk223 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk223_ledger).1

theorem priceD6Chunk223_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk223) 146932807680000000000000 1123372103400 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk223_ledger).2

def priceD6Chunk224 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 277913387865828820000000⟩, ⟨0, 277913160945952560000000⟩)
  | .score2 => (⟨0, 132339655571654130318320⟩, ⟨0, 132339547514613419818560⟩)
  | .score3 => (⟨158807512600168292972784, 0⟩, ⟨158807642268662529547748, 0⟩)
  | .score4 => (⟨137786991193499269646964, 0⟩, ⟨137787103113926912882630, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨132339547514613419818560, 0⟩, ⟨132339655571654130318320, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨39701880135136080000000, 0⟩, ⟨39701912552261260000000, 0⟩)

def priceD6Chunk224_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk192 compactSamplesD6Chunk192_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk192 compactSamplesD6Chunk192_checked ⟨1, by decide⟩]

theorem priceD6Chunk224_ledger : (compactLinkedCheck geometryD6Chunk224 priceD6Chunk224_scores priceD6Chunk224 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk224) 146932807680000000000000 561686051700) = true := by decide +kernel

theorem priceD6Chunk224_checked : compactChargeCheck geometryD6Chunk224 priceD6Chunk224 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk224_ledger).1

theorem priceD6Chunk224_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk224) 146932807680000000000000 561686051700 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk224_ledger).2

end Goldbach.DS6.Finite
