import Goldbach.DoubleSieve6Data225GeometryD6Part30C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part66
import Goldbach.DoubleSieve6Data225SamplesD6Part67

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk149 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 21699863539467120000000⟩, ⟨0, 21699852423207840000000⟩)
  | .score2 => (⟨0, 15155455634260029383184⟩, ⟨0, 15155447870525753793888⟩)
  | .score3 => (⟨12769321675976987702070, 0⟩, ⟨12769328229836408129082, 0⟩)
  | .score4 => (⟨15942502989347969058988, 0⟩, ⟨15942511147953486357436, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨15155447870525753793888, 0⟩, ⟨15155455634260029383184, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3099978917601120000000, 0⟩, ⟨3099980505638160000000, 0⟩)

def priceD6Chunk149_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk132 compactSamplesD6Chunk132_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk133 compactSamplesD6Chunk133_checked ⟨0, by decide⟩]

theorem priceD6Chunk149_ledger : (compactLinkedCheck geometryD6Chunk149 priceD6Chunk149_scores priceD6Chunk149 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk149) 146932807680000000000000 45339605820) = true := by decide +kernel

theorem priceD6Chunk149_checked : compactChargeCheck geometryD6Chunk149 priceD6Chunk149 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk149_ledger).1

theorem priceD6Chunk149_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk149) 146932807680000000000000 45339605820 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk149_ledger).2

end Goldbach.DS6.Finite
