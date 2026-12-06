import Goldbach.DoubleSieve6Data225GeometryD6Part39E
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part82

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk195 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 10337537473685691660000000⟩, ⟨0, 10337535009569757060000000⟩)
  | .score2 => (⟨0, 5360202931349437000850248⟩, ⟨0, 5360201653660094693817368⟩)
  | .score3 => (⟨382871628733935411223122, 0⟩, ⟨382871719997479418201142, 0⟩)
  | .score4 => (⟨5870697043777175135784230, 0⟩, ⟨5870698443151215406388530, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨5360201653660094693817368, 0⟩, ⟨5360202931349437000850248, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1148615001063306340000000, 0⟩, ⟨1148615274853965740000000, 0⟩)

def priceD6Chunk195_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk164 compactSamplesD6Chunk164_checked ⟨0, by decide⟩]

theorem priceD6Chunk195_ledger : (compactLinkedCheck geometryD6Chunk195 priceD6Chunk195_scores priceD6Chunk195 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk195) 146932807680000000000000 16631321246820) = true := by decide +kernel

theorem priceD6Chunk195_checked : compactChargeCheck geometryD6Chunk195 priceD6Chunk195 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk195_ledger).1

theorem priceD6Chunk195_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk195) 146932807680000000000000 16631321246820 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk195_ledger).2

end Goldbach.DS6.Finite
