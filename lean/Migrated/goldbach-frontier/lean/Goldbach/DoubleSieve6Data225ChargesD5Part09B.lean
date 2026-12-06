import Goldbach.DoubleSieve6Data225GeometryD5Part09B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD5Part17
import Goldbach.DoubleSieve6Data225SamplesD5Part18

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD5Chunk044 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨50894177820906801540000000, 0⟩, ⟨50894199273261744500000000, 0⟩)
  | .score2 => (⟨21899560269382056671012206, 0⟩, ⟨21899571169330629551111292, 0⟩)
  | .score3 => (⟨41139058926948871234482468, 0⟩, ⟨41139087041649040277517750, 0⟩)
  | .score4 => (⟨33819450855341845125884266, 0⟩, ⟨33819467550793837152019210, 0⟩)
  | .residual1 => (⟨50894177820906801540000000, 0⟩, ⟨50894199273261744500000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨24313271950541904878908284, 0⟩, ⟨24313280841924988196219858, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨56043593759202363280000000, 0⟩, ⟨56043630654846158780000000, 0⟩)

def priceD5Chunk044_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk068 compactSamplesD5Chunk068_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk069 compactSamplesD5Chunk069_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk069 compactSamplesD5Chunk069_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk069 compactSamplesD5Chunk069_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk070 compactSamplesD5Chunk070_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk070 compactSamplesD5Chunk070_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk070 compactSamplesD5Chunk070_checked ⟨2, by decide⟩]

theorem priceD5Chunk044_ledger : (compactLinkedCheck geometryD5Chunk044 priceD5Chunk044_scores priceD5Chunk044 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk044) 18139852800000000 1289449332) = true := by decide +kernel

theorem priceD5Chunk044_checked : compactChargeCheck geometryD5Chunk044 priceD5Chunk044 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk044_ledger).1

theorem priceD5Chunk044_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk044) 18139852800000000 1289449332 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk044_ledger).2

def priceD5Chunk045 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨703616123511469649240000000, 0⟩, ⟨703616297474765319960000000, 0⟩)
  | .score2 => (⟨360887088609800924071226858, 0⟩, ⟨360887174830390521892673142, 0⟩)
  | .score3 => (⟨3617865540243267957014184, 0⟩, ⟨3617868395877197940259296, 0⟩)
  | .score4 => (⟨39212013140446812365138380, 0⟩, ⟨39212029694099561566034508, 0⟩)
  | .residual1 => (⟨703616123511469649240000000, 0⟩, ⟨703616297474765319960000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨699998257971226381282985816, 0⟩, ⟨699998429078888122019740704, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨161467348391326588320000000, 0⟩, ⟨161467390542760205760000000, 0⟩)

def priceD5Chunk045_scores : List (CompactVerifiedSample 5) := [
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk071 compactSamplesD5Chunk071_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk071 compactSamplesD5Chunk071_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk071 compactSamplesD5Chunk071_checked ⟨2, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk072 compactSamplesD5Chunk072_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk072 compactSamplesD5Chunk072_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD5Chunk072 compactSamplesD5Chunk072_checked ⟨2, by decide⟩]

theorem priceD5Chunk045_ledger : (compactLinkedCheck geometryD5Chunk045 priceD5Chunk045_scores priceD5Chunk045 &&
    volumeSumCheck (packetsToGeometry geometryD5Chunk045) 18139852800000000 4474761495) = true := by decide +kernel

theorem priceD5Chunk045_checked : compactChargeCheck geometryD5Chunk045 priceD5Chunk045 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD5Chunk045_ledger).1

theorem priceD5Chunk045_volume : volumeSumCheck (packetsToGeometry geometryD5Chunk045) 18139852800000000 4474761495 = true :=
  (Bool.and_eq_true_iff.mp priceD5Chunk045_ledger).2

end Goldbach.DS6.Finite
