import Goldbach.DoubleSieve6Data225GeometryD7Part46
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part129
import Goldbach.DoubleSieve6Data225SamplesD7Part130
import Goldbach.DoubleSieve6Data225SamplesD7Part131

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk226 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 57639138808400000000⟩, ⟨0, 57639091621820000000⟩)
  | .score2 => (⟨0, 333025877242167335720⟩, ⟨0, 333025604608805293406⟩)
  | .score3 => (⟨499538784449258063030, 0⟩, ⟨499539193399610198600, 0⟩)
  | .score4 => (⟨2106914287903061950482, 0⟩, ⟨2106916012740785826840, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨333025604608805293406, 0⟩, ⟨333025877242167335720, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨57639091621820000000, 0⟩, ⟨57639138808400000000, 0⟩)

def priceD7Chunk226_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk257 compactSamplesD7Chunk257_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk258 compactSamplesD7Chunk258_checked ⟨0, by decide⟩]

theorem priceD7Chunk226_ledger : (compactLinkedCheck geometryD7Chunk226 priceD7Chunk226_scores priceD7Chunk226 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk226) 9330821018910720000000000000000 3168158969833200) = true := by decide +kernel

theorem priceD7Chunk226_checked : compactChargeCheck geometryD7Chunk226 priceD7Chunk226 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk226_ledger).1

theorem priceD7Chunk226_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk226) 9330821018910720000000000000000 3168158969833200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk226_ledger).2

def priceD7Chunk227 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨42845355707100000000, 0⟩, ⟨42845404192140000000, 0⟩)
  | .score2 => (⟨0, 366336601457977384348⟩, ⟨0, 366336349655826410220⟩)
  | .score3 => (⟨754134328560636686780, 0⟩, ⟨754134766978648605940, 0⟩)
  | .score4 => (⟨2937031528912686914980, 0⟩, ⟨2937033305731197037656, 0⟩)
  | .residual1 => (⟨61388782928560000000, 0⟩, ⟨61388801142900000000, 0⟩)
  | .residual2 => (⟨366336349655826410220, 0⟩, ⟨366336601457977384348, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨79932179879320000000, 0⟩, ⟨79932228364360000000, 0⟩)

def priceD7Chunk227_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk259 compactSamplesD7Chunk259_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk260 compactSamplesD7Chunk260_checked ⟨0, by decide⟩]

theorem priceD7Chunk227_ledger : (compactLinkedCheck geometryD7Chunk227 priceD7Chunk227_scores priceD7Chunk227 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk227) 9330821018910720000000000000000 4412792850839100) = true := by decide +kernel

theorem priceD7Chunk227_checked : compactChargeCheck geometryD7Chunk227 priceD7Chunk227 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk227_ledger).1

theorem priceD7Chunk227_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk227) 9330821018910720000000000000000 4412792850839100 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk227_ledger).2

def priceD7Chunk228 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨30905235502760000000, 0⟩, ⟨30905256296940000000, 0⟩)
  | .score2 => (⟨0, 130488720159976523838⟩, ⟨0, 130488632362421670852⟩)
  | .score3 => (⟨298750604709140749540, 0⟩, ⟨298750805719543950510, 0⟩)
  | .score4 => (⟨1137361524588374313284, 0⟩, ⟨1137362289847071832446, 0⟩)
  | .residual1 => (⟨30905235502760000000, 0⟩, ⟨30905256296940000000, 0⟩)
  | .residual2 => (⟨130488632362421670852, 0⟩, ⟨130488720159976523838, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨30905235502760000000, 0⟩, ⟨30905256296940000000, 0⟩)

def priceD7Chunk228_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk261 compactSamplesD7Chunk261_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk262 compactSamplesD7Chunk262_checked ⟨0, by decide⟩]

theorem priceD7Chunk228_ledger : (compactLinkedCheck geometryD7Chunk228 priceD7Chunk228_scores priceD7Chunk228 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk228) 9330821018910720000000000000000 1697228019553500) = true := by decide +kernel

theorem priceD7Chunk228_checked : compactChargeCheck geometryD7Chunk228 priceD7Chunk228 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk228_ledger).1

theorem priceD7Chunk228_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk228) 9330821018910720000000000000000 1697228019553500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk228_ledger).2

end Goldbach.DS6.Finite
