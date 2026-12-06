import Goldbach.DoubleSieve6Data225GeometryD5Part04
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD5Part08
import Goldbach.DoubleSieve6Data225SamplesD5Part09

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD5Chunk016 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨59198408489170374780000000, 0⟩, ⟨59198433671296456230000000, 0⟩)
  | .score2 => (⟨54552418793899079671439500, 0⟩, ⟨54552437433880570402144348, 0⟩)
  | .score3 => (⟨20390501069700104760000000, 0⟩, ⟨20390507480178861850000000, 0⟩)
  | .score4 => (⟨51638888826166620728332354, 0⟩, ⟨51638906536881832700902544, 0⟩)
  | .residual1 => (⟨66620887446130801860000000, 0⟩, ⟨66620909392618618570000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨56669276668964885940000000, 0⟩, ⟨56669295602647701640000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨56309236881659136660000000, 0⟩, ⟨56309256237475395040000000, 0⟩)

def priceD5Chunk016_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk031 compactSamplesD5Chunk031_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk031 compactSamplesD5Chunk031_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk031 compactSamplesD5Chunk031_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk032 compactSamplesD5Chunk032_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk032 compactSamplesD5Chunk032_checked ⟨1, by decide⟩]

theorem priceD5Chunk016_ledger : (compactLinkedCheck geometryD5Chunk016 priceD5Chunk016_scores priceD5Chunk016 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk016) 18139852800000000 1330106208) = true := by decide +kernel

theorem priceD5Chunk016_checked : compactChargeCheck geometryD5Chunk016 priceD5Chunk016 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk016_ledger).1

theorem priceD5Chunk016_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk016) 18139852800000000 1330106208 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk016_ledger).2

def priceD5Chunk017 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨279680615409744301220000000, 0⟩, ⟨279680928719980102900000000, 0⟩)
  | .score2 => (⟨174010362888881274935439052, 0⟩, ⟨174010559501652554443009130, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨129084863212096533746975172, 0⟩, ⟨129085008097162695162736116, 0⟩)
  | .residual1 => (⟨279680615409744301220000000, 0⟩, ⟨279680928719980102900000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨279680615409744301220000000, 0⟩, ⟨279680928719980102900000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨128641237712139259800000000, 0⟩, ⟨128641383332578825260000000, 0⟩)

def priceD5Chunk017_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk032 compactSamplesD5Chunk032_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk033 compactSamplesD5Chunk033_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk033 compactSamplesD5Chunk033_checked ⟨1, by decide⟩]

theorem priceD5Chunk017_ledger : (compactLinkedCheck geometryD5Chunk017 priceD5Chunk017_scores priceD5Chunk017 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk017) 18139852800000000 3134229132) = true := by decide +kernel

theorem priceD5Chunk017_checked : compactChargeCheck geometryD5Chunk017 priceD5Chunk017 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk017_ledger).1

theorem priceD5Chunk017_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk017) 18139852800000000 3134229132 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk017_ledger).2

def priceD5Chunk018 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨183523286033844182820000000, 0⟩, ⟨183523350161998936900000000, 0⟩)
  | .score2 => (⟨214750648140149103139787668, 0⟩, ⟨214750714385347433433794948, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨127153727287520643408135670, 0⟩, ⟨127153769805748940909493946, 0⟩)
  | .residual1 => (⟨183523286033844182820000000, 0⟩, ⟨183523350161998936900000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨183523286033844182820000000, 0⟩, ⟨183523350161998936900000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨175700335735888461960000000, 0⟩, ⟨175700389578068937920000000, 0⟩)

def priceD5Chunk018_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk033 compactSamplesD5Chunk033_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk034 compactSamplesD5Chunk034_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk034 compactSamplesD5Chunk034_checked ⟨1, by decide⟩]

theorem priceD5Chunk018_ledger : (compactLinkedCheck geometryD5Chunk018 priceD5Chunk018_scores priceD5Chunk018 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk018) 18139852800000000 4190012142) = true := by decide +kernel

theorem priceD5Chunk018_checked : compactChargeCheck geometryD5Chunk018 priceD5Chunk018 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk018_ledger).1

theorem priceD5Chunk018_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk018) 18139852800000000 4190012142 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk018_ledger).2

end Goldbach.DS6.Finite
