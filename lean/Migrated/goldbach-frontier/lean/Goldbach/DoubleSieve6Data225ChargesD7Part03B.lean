import Goldbach.DoubleSieve6Data225GeometryD7Part03B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part11
import Goldbach.DoubleSieve6Data225SamplesD7Part12

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk014 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 936375450439360000000⟩, ⟨0, 936375411039320000000⟩)
  | .score2 => (⟨0, 3971376093824319216730⟩, ⟨0, 3971375926739031825560⟩)
  | .score3 => (⟨2224327033007310000000, 0⟩, ⟨2224327126582380000000, 0⟩)
  | .score4 => (⟨10041532777277590878436, 0⟩, ⟨10041533199733406189758, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3971375926739031825560, 0⟩, ⟨3971376093824319216730, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨195107239419120000000, 0⟩, ⟨195107247627460000000, 0⟩)

def priceD7Chunk014_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk021 compactSamplesD7Chunk021_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk022 compactSamplesD7Chunk022_checked ⟨0, by decide⟩]

theorem priceD7Chunk014_ledger : (compactLinkedCheck geometryD7Chunk014 priceD7Chunk014_scores priceD7Chunk014 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk014) 9330821018910720000000000000000 10971546550272000) = true := by decide +kernel

theorem priceD7Chunk014_checked : compactChargeCheck geometryD7Chunk014 priceD7Chunk014 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk014_ledger).1

theorem priceD7Chunk014_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk014) 9330821018910720000000000000000 10971546550272000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk014_ledger).2

def priceD7Chunk015 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 386816641906200000000⟩, ⟨0, 386816549058840000000⟩)
  | .score2 => (⟨0, 1389674276474918393850⟩, ⟨0, 1389673942912258848570⟩)
  | .score3 => (⟨676928960852970000000, 0⟩, ⟨676929123335850000000, 0⟩)
  | .score4 => (⟨3309429828437957407162, 0⟩, ⟨3309430622798548812410, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1389673942912258848570, 0⟩, ⟨1389674276474918393850, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨64469424843140000000, 0⟩, ⟨64469440317700000000, 0⟩)

def priceD7Chunk015_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk023 compactSamplesD7Chunk023_checked ⟨0, by decide⟩]

theorem priceD7Chunk015_ledger : (compactLinkedCheck geometryD7Chunk015 priceD7Chunk015_scores priceD7Chunk015 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk015) 9330821018910720000000000000000 3631068652604400) = true := by decide +kernel

theorem priceD7Chunk015_checked : compactChargeCheck geometryD7Chunk015 priceD7Chunk015 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk015_ledger).1

theorem priceD7Chunk015_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk015) 9330821018910720000000000000000 3631068652604400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk015_ledger).2

end Goldbach.DS6.Finite
