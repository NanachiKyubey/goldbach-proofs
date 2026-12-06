import Goldbach.DoubleSieve6Data225GeometryD6Part38
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part80

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk186 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 626512252549691360000000⟩, ⟨0, 626511625069804320000000⟩)
  | .score2 => (⟨0, 382868482179475495474108⟩, ⟨0, 382868098719661307564196⟩)
  | .score3 => (⟨247994179702534001084964, 0⟩, ⟨247994428079984058752572, 0⟩)
  | .score4 => (⟨400271189844339377886630, 0⟩, ⟨400271590734140841520490, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨382868098719661307564196, 0⟩, ⟨382868482179475495474108, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨78313953133725540000000, 0⟩, ⟨78314031568711420000000, 0⟩)

def priceD6Chunk186_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk159 compactSamplesD6Chunk159_checked ⟨1, by decide⟩]

theorem priceD6Chunk186_ledger : (compactLinkedCheck geometryD6Chunk186 priceD6Chunk186_scores priceD6Chunk186 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk186) 146932807680000000000000 1156311458640) = true := by decide +kernel

theorem priceD6Chunk186_checked : compactChargeCheck geometryD6Chunk186 priceD6Chunk186 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk186_ledger).1

theorem priceD6Chunk186_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk186) 146932807680000000000000 1156311458640 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk186_ledger).2

end Goldbach.DS6.Finite
