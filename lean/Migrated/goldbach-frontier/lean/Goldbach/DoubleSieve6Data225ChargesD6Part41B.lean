import Goldbach.DoubleSieve6Data225GeometryD6Part41B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part84

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk202 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 6565181083236981720000000⟩, ⟨0, 6565176753371949240000000⟩)
  | .score2 => (⟨0, 3566270119617292349437592⟩, ⟨0, 3566267767592558905875064⟩)
  | .score3 => (⟨1823660136323577529200564, 0⟩, ⟨1823661339063816219589092, 0⟩)
  | .score4 => (⟨3566267694646150535075628, 0⟩, ⟨3566270046670835869026684, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3566267767592558905875064, 0⟩, ⟨3566270119617292349437592, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨72946408370799436, 0⟩, ⟨72946456480410908, 0⟩)
  | .rough => (⟨729464083707994360000000, 0⟩, ⟨729464564804109080000000, 0⟩)

def priceD6Chunk202_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk167 compactSamplesD6Chunk167_checked ⟨1, by decide⟩]

theorem priceD6Chunk202_ledger : (compactLinkedCheck geometryD6Chunk202 priceD6Chunk202_scores priceD6Chunk202 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk202) 146932807680000000000000 10843104325980) = true := by decide +kernel

theorem priceD6Chunk202_checked : compactChargeCheck geometryD6Chunk202 priceD6Chunk202 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk202_ledger).1

theorem priceD6Chunk202_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk202) 146932807680000000000000 10843104325980 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk202_ledger).2

end Goldbach.DS6.Finite
