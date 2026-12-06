import Goldbach.DoubleSieve6Data225GeometryD6Part18B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part37

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk089 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 594329074235485120000000⟩, ⟨0, 594328597866361820000000⟩)
  | .score2 => (⟨0, 528292372698137823522496⟩, ⟨0, 528291949259027509065356⟩)
  | .score3 => (⟨424520427047401300000000, 0⟩, ⟨424520767311060800000000, 0⟩)
  | .score4 => (⟨528291864354942099585096, 0⟩, ⟨528292287793984361310336, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨528291949259027509065356, 0⟩, ⟨528292372698137823522496, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨84904085409480260, 0⟩, ⟨84904153462212160, 0⟩)
  | .rough => (⟨84904085409480260000000, 0⟩, ⟨84904153462212160000000, 0⟩)

def priceD6Chunk089_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk074 compactSamplesD6Chunk074_checked ⟨0, by decide⟩]

theorem priceD6Chunk089_ledger : (compactLinkedCheck geometryD6Chunk089 priceD6Chunk089_scores priceD6Chunk089 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk089) 146932807680000000000000 1250006385600) = true := by decide +kernel

theorem priceD6Chunk089_checked : compactChargeCheck geometryD6Chunk089 priceD6Chunk089 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk089_ledger).1

theorem priceD6Chunk089_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk089) 146932807680000000000000 1250006385600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk089_ledger).2

end Goldbach.DS6.Finite
