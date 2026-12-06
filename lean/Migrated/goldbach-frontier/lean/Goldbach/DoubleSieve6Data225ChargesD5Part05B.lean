import Goldbach.DoubleSieve6Data225GeometryD5Part05B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD5Part11
import Goldbach.DoubleSieve6Data225SamplesD5Part12

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD5Chunk024 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨95309263477255998560000000, 0⟩, ⟨95309387384822588740000000, 0⟩)
  | .score2 => (⟨16066151644144054612689288, 0⟩, ⟨16066168759427123102206062, 0⟩)
  | .score3 => (⟨116950942248323351276152310, 0⟩, ⟨116951014810113698180801844, 0⟩)
  | .score4 => (⟨126914547998646101144529002, 0⟩, ⟨126914605716861807127116852, 0⟩)
  | .residual1 => (⟨130229249830871793350000000, 0⟩, ⟨130229368702732091660000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨48198288900457944993847690, 0⟩, ⟨48198340246234188269198156, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨168413875857423482260000000, 0⟩, ⟨168413939811269145660000000, 0⟩)

def priceD5Chunk024_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk043 compactSamplesD5Chunk043_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk043 compactSamplesD5Chunk043_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk043 compactSamplesD5Chunk043_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk044 compactSamplesD5Chunk044_checked ⟨0, by decide⟩]

theorem priceD5Chunk024_ledger : (compactLinkedCheck geometryD5Chunk024 priceD5Chunk024_scores priceD5Chunk024 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk024) 18139852800000000 3603034332) = true := by decide +kernel

theorem priceD5Chunk024_checked : compactChargeCheck geometryD5Chunk024 priceD5Chunk024 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk024_ledger).1

theorem priceD5Chunk024_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk024) 18139852800000000 3603034332 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk024_ledger).2

def priceD5Chunk025 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨17591578214034688340000000, 0⟩, ⟨17591668299721686540000000, 0⟩)
  | .score2 => (⟨20992740777943670757547522, 0⟩, ⟨20992753943721388454982442, 0⟩)
  | .score3 => (⟨56599804673941846018225272, 0⟩, ⟨56599839481988367594722992, 0⟩)
  | .score4 => (⟨108189395336759345827347840, 0⟩, ⟨108189436007011405081292996, 0⟩)
  | .residual1 => (⟨113601835405816888240000000, 0⟩, ⟨113601908719410140880000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨57002030731875042221774728, 0⟩, ⟨57002069237421773285277008, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨152207830275215075260000000, 0⟩, ⟨152207878157861355020000000, 0⟩)

def priceD5Chunk025_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk044 compactSamplesD5Chunk044_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk044 compactSamplesD5Chunk044_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk045 compactSamplesD5Chunk045_checked ⟨0, by decide⟩]

theorem priceD5Chunk025_ledger : (compactLinkedCheck geometryD5Chunk025 priceD5Chunk025_scores priceD5Chunk025 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk025) 18139852800000000 3310176852) = true := by decide +kernel

theorem priceD5Chunk025_checked : compactChargeCheck geometryD5Chunk025 priceD5Chunk025 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk025_ledger).1

theorem priceD5Chunk025_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk025) 18139852800000000 3310176852 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk025_ledger).2

end Goldbach.DS6.Finite
