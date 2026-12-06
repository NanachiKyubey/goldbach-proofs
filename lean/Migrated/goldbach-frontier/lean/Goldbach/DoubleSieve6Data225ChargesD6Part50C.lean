import Goldbach.DoubleSieve6Data225GeometryD6Part50C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part108

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk250 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 7147036600586649360000000⟩, ⟨0, 7147031323400826480000000⟩)
  | .score2 => (⟨0, 2823519555863287066208368⟩, ⟨0, 2823517471049929652715024⟩)
  | .score3 => (⟨2382343615644023862203856, 0⟩, ⟨2382345374705847551407792, 0⟩)
  | .score4 => (⟨3176457810075708837713496, 0⟩, ⟨3176460155491219669927272, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2823517471049929652715024, 0⟩, ⟨2823519555863287066208368, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨794114591488980720000000, 0⟩, ⟨794115177842961040000000, 0⟩)

def priceD6Chunk250_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk216 compactSamplesD6Chunk216_checked ⟨0, by decide⟩]

theorem priceD6Chunk250_ledger : (compactLinkedCheck geometryD6Chunk250 priceD6Chunk250_scores priceD6Chunk250 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk250) 146932807680000000000000 11840572726200) = true := by decide +kernel

theorem priceD6Chunk250_checked : compactChargeCheck geometryD6Chunk250 priceD6Chunk250 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk250_ledger).1

theorem priceD6Chunk250_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk250) 146932807680000000000000 11840572726200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk250_ledger).2

end Goldbach.DS6.Finite
