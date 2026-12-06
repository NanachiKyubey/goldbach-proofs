import Goldbach.DoubleSieve6Data225GeometryD7Part07C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part21

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk033 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 416548694562720000000⟩, ⟨0, 416548152336000000000⟩)
  | .score2 => (⟨0, 2036459758057586594340⟩, ⟨0, 2036457107172085242000⟩)
  | .score3 => (⟨1249644457008000000000, 0⟩, ⟨1249646083688160000000, 0⟩)
  | .score4 => (⟨5368841805174894822000, 0⟩, ⟨5368848793873478390940, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2036457107172085242000, 0⟩, ⟨2036459758057586594340, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨104137038084000000000, 0⟩, ⟨104137173640680000000, 0⟩)

def priceD7Chunk033_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk041 compactSamplesD7Chunk041_checked ⟨0, by decide⟩]

theorem priceD7Chunk033_ledger : (compactLinkedCheck geometryD7Chunk033 priceD7Chunk033_scores priceD7Chunk033 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk033) 9330821018910720000000000000000 5851491493478400) = true := by decide +kernel

theorem priceD7Chunk033_checked : compactChargeCheck geometryD7Chunk033 priceD7Chunk033 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk033_ledger).1

theorem priceD7Chunk033_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk033) 9330821018910720000000000000000 5851491493478400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk033_ledger).2

def priceD7Chunk034 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 247643352539080000000⟩, ⟨0, 247643054984040000000⟩)
  | .score2 => (⟨0, 2173757690744561081770⟩, ⟨0, 2173755078873295457010⟩)
  | .score3 => (⟨1671590621142270000000, 0⟩, ⟨1671592629638790000000, 0⟩)
  | .score4 => (⟨6411202286740975163754, 0⟩, ⟨6411209990108844705858, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2173755078873295457010, 0⟩, ⟨2173757690744561081770, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨123821527492020000000, 0⟩, ⟨123821676269540000000, 0⟩)

def priceD7Chunk034_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk042 compactSamplesD7Chunk042_checked ⟨0, by decide⟩]

theorem priceD7Chunk034_ledger : (compactLinkedCheck geometryD7Chunk034 priceD7Chunk034_scores priceD7Chunk034 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk034) 9330821018910720000000000000000 6948646148505600) = true := by decide +kernel

theorem priceD7Chunk034_checked : compactChargeCheck geometryD7Chunk034 priceD7Chunk034 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk034_ledger).1

theorem priceD7Chunk034_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk034) 9330821018910720000000000000000 6948646148505600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk034_ledger).2

end Goldbach.DS6.Finite
