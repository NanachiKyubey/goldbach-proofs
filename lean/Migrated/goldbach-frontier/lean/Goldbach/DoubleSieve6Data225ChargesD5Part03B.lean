import Goldbach.DoubleSieve6Data225GeometryD5Part03B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD5Part07
import Goldbach.DoubleSieve6Data225SamplesD5Part08

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD5Chunk014 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 63667700614602634490000000⟩, ⟨0, 63667652710119614710000000⟩)
  | .score2 => (⟨80485079195258776903268794, 0⟩, ⟨80485140462198324197100452, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨72017120208555322970978064, 0⟩, ⟨72017168975604998489140344, 0⟩)
  | .residual1 => (⟨649333563930051390000000, 0⟩, ⟨649333840218006330000000, 0⟩)
  | .residual2 => (⟨7146321476745235894494388, 0⟩, ⟨7146326768759236334178386, 0⟩)
  | .residual3 => (⟨649333563930051390000000, 0⟩, ⟨649333840218006330000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨97906088896940145040000000, 0⟩, ⟨97906154702459465660000000, 0⟩)

def priceD5Chunk014_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk028 compactSamplesD5Chunk028_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk028 compactSamplesD5Chunk028_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk029 compactSamplesD5Chunk029_checked ⟨0, by decide⟩]

theorem priceD5Chunk014_ledger : (compactLinkedCheck geometryD5Chunk014 priceD5Chunk014_scores priceD5Chunk014 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk014) 18139852800000000 2301011304) = true := by decide +kernel

theorem priceD5Chunk014_checked : compactChargeCheck geometryD5Chunk014 priceD5Chunk014 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk014_ledger).1

theorem priceD5Chunk014_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk014) 18139852800000000 2301011304 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk014_ledger).2

def priceD5Chunk015 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨19839693599446149500000000, 0⟩, ⟨19839712296678828720000000, 0⟩)
  | .score2 => (⟨31045514724824708032537120, 0⟩, ⟨31045544215283929743923490, 0⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨25405941563997636524539974, 0⟩, ⟨25405965545838523768316756, 0⟩)
  | .residual1 => (⟨19839693599446149500000000, 0⟩, ⟨19839712296678828720000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨19839693599446149500000000, 0⟩, ⟨19839712296678828720000000, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨22910219273892811120000000, 0⟩, ⟨22910240997859284220000000, 0⟩)

def priceD5Chunk015_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk029 compactSamplesD5Chunk029_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk029 compactSamplesD5Chunk029_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk030 compactSamplesD5Chunk030_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk030 compactSamplesD5Chunk030_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk030 compactSamplesD5Chunk030_checked ⟨2, by decide⟩]

theorem priceD5Chunk015_ledger : (compactLinkedCheck geometryD5Chunk015 priceD5Chunk015_scores priceD5Chunk015 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk015) 18139852800000000 571597152) = true := by decide +kernel

theorem priceD5Chunk015_checked : compactChargeCheck geometryD5Chunk015 priceD5Chunk015 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk015_ledger).1

theorem priceD5Chunk015_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk015) 18139852800000000 571597152 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk015_ledger).2

end Goldbach.DS6.Finite
