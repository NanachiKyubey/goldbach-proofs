import Goldbach.DoubleSieve6Data225GeometryD6Part01B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part02
import Goldbach.DoubleSieve6Data225SamplesD6Part03

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk004 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 27853387558568910000000⟩, ⟨0, 27853383249623340000000⟩)
  | .score2 => (⟨0, 43109050479306346777052⟩, ⟨0, 43109043742177582477996⟩)
  | .score3 => (⟨40305666891775110000000, 0⟩, ⟨40305673586895150000000, 0⟩)
  | .score4 => (⟨57737513192971754411470, 0⟩, ⟨57737521920668473347752, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨43109043742177582477996, 0⟩, ⟨43109050479306346777052, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨6189640722138520000000, 0⟩, ⟨6189641679681980000000, 0⟩)

def priceD6Chunk004_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk004 compactSamplesD6Chunk004_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk004 compactSamplesD6Chunk004_checked ⟨1, by decide⟩]

theorem priceD6Chunk004_ledger : (compactLinkedCheck geometryD6Chunk004 priceD6Chunk004_scores priceD6Chunk004 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk004) 146932807680000000000000 84171376800) = true := by decide +kernel

theorem priceD6Chunk004_checked : compactChargeCheck geometryD6Chunk004 priceD6Chunk004 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk004_ledger).1

theorem priceD6Chunk004_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk004) 146932807680000000000000 84171376800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk004_ledger).2

def priceD6Chunk005 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 98517547200081330000000⟩, ⟨0, 98517453293826990000000⟩)
  | .score2 => (⟨0, 164548848011309084083328⟩, ⟨0, 164548690497635619066412⟩)
  | .score3 => (⟨224046840061169430000000, 0⟩, ⟨224047058122423440000000, 0⟩)
  | .score4 => (⟨168001817133479249864704, 0⟩, ⟨168001975271316315737954, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨164548690497635619066412, 0⟩, ⟨164548848011309084083328, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨32414320168218540, 0⟩, ⟨32414356466712936, 0⟩)
  | .rough => (⟨21892767398628220000000, 0⟩, ⟨21892788266684740000000, 0⟩)

def priceD6Chunk005_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk005 compactSamplesD6Chunk005_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk005 compactSamplesD6Chunk005_checked ⟨1, by decide⟩]

theorem priceD6Chunk005_ledger : (compactLinkedCheck geometryD6Chunk005 priceD6Chunk005_scores priceD6Chunk005 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk005) 146932807680000000000000 305368509600) = true := by decide +kernel

theorem priceD6Chunk005_checked : compactChargeCheck geometryD6Chunk005 priceD6Chunk005 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk005_ledger).1

theorem priceD6Chunk005_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk005) 146932807680000000000000 305368509600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk005_ledger).2

end Goldbach.DS6.Finite
