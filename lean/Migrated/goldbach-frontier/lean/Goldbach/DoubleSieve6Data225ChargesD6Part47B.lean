import Goldbach.DoubleSieve6Data225GeometryD6Part47B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part101

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk234 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2879490169600560980000000⟩, ⟨0, 2879489590469957450000000⟩)
  | .score2 => (⟨0, 1204492160750821989975896⟩, ⟨0, 1204491918500204374725740⟩)
  | .score3 => (⟨1185672116558462703648060, 0⟩, ⟨1185672355023991707045624, 0⟩)
  | .score4 => (⟨1355053687792601937768210, 0⟩, ⟨1355053960324602964659684, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1204491918500204374725740, 0⟩, ⟨1204492160750821989975896, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨338763481231759700000000, 0⟩, ⟨338763549364771880000000, 0⟩)

def priceD6Chunk234_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk201 compactSamplesD6Chunk201_checked ⟨1, by decide⟩]

theorem priceD6Chunk234_ledger : (compactLinkedCheck geometryD6Chunk234 priceD6Chunk234_scores priceD6Chunk234 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk234) 146932807680000000000000 4989739692600) = true := by decide +kernel

theorem priceD6Chunk234_checked : compactChargeCheck geometryD6Chunk234 priceD6Chunk234 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk234_ledger).1

theorem priceD6Chunk234_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk234) 146932807680000000000000 4989739692600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk234_ledger).2

end Goldbach.DS6.Finite
