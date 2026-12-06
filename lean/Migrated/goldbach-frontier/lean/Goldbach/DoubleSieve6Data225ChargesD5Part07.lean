import Goldbach.DoubleSieve6Data225GeometryD5Part07
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD5Part14

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD5Chunk031 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨92737526523349918400000000, 0⟩, ⟨92737615019511362100000000, 0⟩)
  | .score2 => (⟨142094161380312457139556494, 0⟩, ⟨142094247459585669370736000, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨90571322346452267973681300, 0⟩, ⟨90571379530628466777526968, 0⟩)
  | .residual1 => (⟨99149854016549448200000000, 0⟩, ⟨99149936551880848660000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨99149854016549448200000000, 0⟩, ⟨99149936551880848660000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨132218316089194398420000000, 0⟩, ⟨132218405712506932900000000, 0⟩)

def priceD5Chunk031_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk053 compactSamplesD5Chunk053_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk053 compactSamplesD5Chunk053_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk053 compactSamplesD5Chunk053_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk054 compactSamplesD5Chunk054_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk054 compactSamplesD5Chunk054_checked ⟨1, by decide⟩]

theorem priceD5Chunk031_ledger : (compactLinkedCheck geometryD5Chunk031 priceD5Chunk031_scores priceD5Chunk031 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk031) 18139852800000000 3204000870) = true := by decide +kernel

theorem priceD5Chunk031_checked : compactChargeCheck geometryD5Chunk031 priceD5Chunk031 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk031_ledger).1

theorem priceD5Chunk031_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk031) 18139852800000000 3204000870 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk031_ledger).2

def priceD5Chunk032 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨214382477841912517540000000, 0⟩, ⟨214382698573676270400000000, 0⟩)
  | .score2 => (⟨121629915851033570040887530, 0⟩, ⟨121630044145270362302926410, 0⟩)
  | .score3 => (⟨4998757848244242087992310, 0⟩, ⟨4998761068718556020528712, 0⟩)
  | .score4 => (⟨65480451867106422368975758, 0⟩, ⟨65480519019986604965672340, 0⟩)
  | .residual1 => (⟨214382477841912517540000000, 0⟩, ⟨214382698573676270400000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨209383719993668275452007690, 0⟩, ⟨209383937504957714379471288, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨57991391685879944040000000, 0⟩, ⟨57991452728155536500000000, 0⟩)

def priceD5Chunk032_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk054 compactSamplesD5Chunk054_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk055 compactSamplesD5Chunk055_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk055 compactSamplesD5Chunk055_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk055 compactSamplesD5Chunk055_checked ⟨2, by decide⟩]

theorem priceD5Chunk032_ledger : (compactLinkedCheck geometryD5Chunk032 priceD5Chunk032_scores priceD5Chunk032 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk032) 18139852800000000 1543504743) = true := by decide +kernel

theorem priceD5Chunk032_checked : compactChargeCheck geometryD5Chunk032 priceD5Chunk032 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk032_ledger).1

theorem priceD5Chunk032_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk032) 18139852800000000 1543504743 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk032_ledger).2

def priceD5Chunk033 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨343461775981787580440000000, 0⟩, ⟨343462210503544792180000000, 0⟩)
  | .score2 => (⟨300946816127611038884632320, 0⟩, ⟨300947200152238694365977760, 0⟩)
  | .score3 => (⟨1632216556400291224470348, 0⟩, ⟨1632217387768575680966922, 0⟩)
  | .score4 => (⟨151996776424532878803637188, 0⟩, ⟨151996969212747285820597870, 0⟩)
  | .residual1 => (⟨343461775981787580440000000, 0⟩, ⟨343462210503544792180000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨341829559425387289215529652, 0⟩, ⟨341829993115776216499033078, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨169282562911460845440000000, 0⟩, ⟨169282778925286899920000000, 0⟩)

def priceD5Chunk033_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk056 compactSamplesD5Chunk056_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk056 compactSamplesD5Chunk056_checked ⟨1, by decide⟩]

theorem priceD5Chunk033_ledger : (compactLinkedCheck geometryD5Chunk033 priceD5Chunk033_scores priceD5Chunk033 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk033) 18139852800000000 4518605682) = true := by decide +kernel

theorem priceD5Chunk033_checked : compactChargeCheck geometryD5Chunk033 priceD5Chunk033 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk033_ledger).1

theorem priceD5Chunk033_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk033) 18139852800000000 4518605682 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk033_ledger).2

end Goldbach.DS6.Finite
