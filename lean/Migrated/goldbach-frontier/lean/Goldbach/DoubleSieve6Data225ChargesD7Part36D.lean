import Goldbach.DoubleSieve6Data225GeometryD7Part36D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part100

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk180 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨541374315922020000000, 0⟩, ⟨541374569112090000000, 0⟩)
  | .score2 => (⟨0, 859323992762223942966⟩, ⟨0, 859323590873560725948⟩)
  | .score3 => (⟨1701462135754920000000, 0⟩, ⟨1701462931495140000000, 0⟩)
  | .score4 => (⟨6931369936850736595596, 0⟩, ⟨6931373178515492187582, 0⟩)
  | .residual1 => (⟨541374315922020000000, 0⟩, ⟨541374569112090000000, 0⟩)
  | .residual2 => (⟨859323590873560725948, 0⟩, ⟨859323992762223942966, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨154678375977720000000, 0⟩, ⟨154678448317740000000, 0⟩)

def priceD7Chunk180_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk199 compactSamplesD7Chunk199_checked ⟨0, by decide⟩]

theorem priceD7Chunk180_ledger : (compactLinkedCheck geometryD7Chunk180 priceD7Chunk180_scores priceD7Chunk180 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk180) 9330821018910720000000000000000 8614612065945900) = true := by decide +kernel

theorem priceD7Chunk180_checked : compactChargeCheck geometryD7Chunk180 priceD7Chunk180 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk180_ledger).1

theorem priceD7Chunk180_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk180) 9330821018910720000000000000000 8614612065945900 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk180_ledger).2

end Goldbach.DS6.Finite
