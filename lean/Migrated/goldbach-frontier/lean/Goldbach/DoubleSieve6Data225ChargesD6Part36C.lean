import Goldbach.DoubleSieve6Data225GeometryD6Part36C
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part78

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk180 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2467623448159589160000000⟩, ⟨0, 2467622277434548780000000⟩)
  | .score2 => (⟨0, 1723419026235995519071512⟩, ⟨0, 1723418208587009979318196⟩)
  | .score3 => (⟨1586328571670463109506446, 0⟩, ⟨1586329324279400914863012, 0⟩)
  | .score4 => (⟨1723418173335263158824642, 0⟩, ⟨1723418990984231973934524, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1723418208587009979318196, 0⟩, ⟨1723419026235995519071512, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨35251746820493554, 0⟩, ⟨35251763545136988, 0⟩)
  | .rough => (⟨352517468204935540000000, 0⟩, ⟨352517635451369880000000, 0⟩)

def priceD6Chunk180_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk156 compactSamplesD6Chunk156_checked ⟨1, by decide⟩]

theorem priceD6Chunk180_ledger : (compactLinkedCheck geometryD6Chunk180 priceD6Chunk180_scores priceD6Chunk180 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk180) 146932807680000000000000 5132786112900) = true := by decide +kernel

theorem priceD6Chunk180_checked : compactChargeCheck geometryD6Chunk180 priceD6Chunk180 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk180_ledger).1

theorem priceD6Chunk180_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk180) 146932807680000000000000 5132786112900 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk180_ledger).2

end Goldbach.DS6.Finite
