import Goldbach.DoubleSieve6Data225GeometryD6Part38D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part81

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk189 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2269598178928773440000000⟩, ⟨0, 2269597589877405920000000⟩)
  | .score2 => (⟨0, 1386976242503478246033832⟩, ⟨0, 1386975882527752168371676⟩)
  | .score3 => (⟨898382360413159927688284, 0⟩, ⟨898382593579321328926888, 0⟩)
  | .score4 => (⟨1450020225349939154133530, 0⟩, ⟨1450020601688194219066460, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1386975882527752168371676, 0⟩, ⟨1386976242503478246033832, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨283699698734675740000000, 0⟩, ⟨283699772366096680000000, 0⟩)

def priceD6Chunk189_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk161 compactSamplesD6Chunk161_checked ⟨0, by decide⟩]

theorem priceD6Chunk189_ledger : (compactLinkedCheck geometryD6Chunk189 priceD6Chunk189_scores priceD6Chunk189 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk189) 146932807680000000000000 4192800315120) = true := by decide +kernel

theorem priceD6Chunk189_checked : compactChargeCheck geometryD6Chunk189 priceD6Chunk189 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk189_ledger).1

theorem priceD6Chunk189_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk189) 146932807680000000000000 4192800315120 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk189_ledger).2

end Goldbach.DS6.Finite
