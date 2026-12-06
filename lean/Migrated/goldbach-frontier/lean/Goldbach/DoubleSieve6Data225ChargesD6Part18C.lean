import Goldbach.DoubleSieve6Data225GeometryD6Part18C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part37

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk090 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2511611936842802500000000⟩, ⟨0, 2511610241424933180000000⟩)
  | .score2 => (⟨0, 2232543361804169239604500⟩, ⟨0, 2232541854766456083745644⟩)
  | .score3 => (⟨1794007315303523700000000, 0⟩, ⟨1794008526316287500000000, 0⟩)
  | .score4 => (⟨2232541495964993023040904, 0⟩, ⟨2232543003002463976347000, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2232541854766456083745644, 0⟩, ⟨2232543361804169239604500, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨358801463060704740, 0⟩, ⟨358801705263257500, 0⟩)
  | .rough => (⟨358801463060704740000000, 0⟩, ⟨358801705263257500000000, 0⟩)

def priceD6Chunk090_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk074 compactSamplesD6Chunk074_checked ⟨1, by decide⟩]

theorem priceD6Chunk090_ledger : (compactLinkedCheck geometryD6Chunk090 priceD6Chunk090_scores priceD6Chunk090 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk090) 146932807680000000000000 5229363888000) = true := by decide +kernel

theorem priceD6Chunk090_checked : compactChargeCheck geometryD6Chunk090 priceD6Chunk090 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk090_ledger).1

theorem priceD6Chunk090_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk090) 146932807680000000000000 5229363888000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk090_ledger).2

end Goldbach.DS6.Finite
