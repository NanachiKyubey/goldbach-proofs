import Goldbach.DoubleSieve6Data225GeometryD7Part20
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part53

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk096 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 16098051319700000000⟩, ⟨0, 16098048789100000000⟩)
  | .score2 => (⟨0, 50082810051036998970⟩, ⟨0, 50082802178061779910⟩)
  | .score3 => (⟨32196097578200000000, 0⟩, ⟨32196102639400000000, 0⟩)
  | .score4 => (⟨167419674888581446018, 0⟩, ⟨167419701206816334206, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨50082802178061779910, 0⟩, ⟨50082810051036998970, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨3219609757820000000, 0⟩, ⟨3219610263940000000, 0⟩)

def priceD7Chunk096_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk106 compactSamplesD7Chunk106_checked ⟨0, by decide⟩]

theorem priceD7Chunk096_ledger : (compactLinkedCheck geometryD7Chunk096 priceD7Chunk096_scores priceD7Chunk096 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk096) 9330821018910720000000000000000 179300495304000) = true := by decide +kernel

theorem priceD7Chunk096_checked : compactChargeCheck geometryD7Chunk096 priceD7Chunk096 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk096_ledger).1

theorem priceD7Chunk096_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk096) 9330821018910720000000000000000 179300495304000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk096_ledger).2

end Goldbach.DS6.Finite
