import Goldbach.DoubleSieve6Data225GeometryD6Part38B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part80

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk187 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3679315396098491680000000⟩, ⟨0, 3679315029956297280000000⟩)
  | .score2 => (⟨0, 2248469835076490641669604⟩, ⟨0, 2248469611322995540355784⟩)
  | .score3 => (⟨1303090724445709328515428, 0⟩, ⟨1303090854121068319589618, 0⟩)
  | .score4 => (⟨2452875935444046237255972, 0⟩, ⟨2452876179538767749891282, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2248469611322995540355784, 0⟩, ⟨2248469835076490641669604, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨459914378744537160000000, 0⟩, ⟨459914424512311460000000, 0⟩)

def priceD6Chunk187_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk160 compactSamplesD6Chunk160_checked ⟨0, by decide⟩]

theorem priceD6Chunk187_ledger : (compactLinkedCheck geometryD6Chunk187 priceD6Chunk187_scores priceD6Chunk187 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk187) 146932807680000000000000 6816783400560) = true := by decide +kernel

theorem priceD6Chunk187_checked : compactChargeCheck geometryD6Chunk187 priceD6Chunk187 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk187_ledger).1

theorem priceD6Chunk187_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk187) 146932807680000000000000 6816783400560 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk187_ledger).2

end Goldbach.DS6.Finite
