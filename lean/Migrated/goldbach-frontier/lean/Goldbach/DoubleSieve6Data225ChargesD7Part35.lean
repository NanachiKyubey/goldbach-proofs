import Goldbach.DoubleSieve6Data225GeometryD7Part35
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part95

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk171 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 515278484306200000000⟩, ⟨0, 515278281076550000000⟩)
  | .score2 => (⟨0, 2290125646513906724120⟩, ⟨0, 2290124743271392681030⟩)
  | .score3 => (⟨1545834843229650000000, 0⟩, ⟨1545835452918600000000, 0⟩)
  | .score4 => (⟨9088116699330529377210, 0⟩, ⟨9088120283752469508840, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2290124743271392681030, 0⟩, ⟨2290125646513906724120, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨206111312430620000000, 0⟩, ⟨206111393722480000000, 0⟩)

def priceD7Chunk171_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk190 compactSamplesD7Chunk190_checked ⟨0, by decide⟩]

theorem priceD7Chunk171_ledger : (compactLinkedCheck geometryD7Chunk171 priceD7Chunk171_scores priceD7Chunk171 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk171) 9330821018910720000000000000000 11505172503249180) = true := by decide +kernel

theorem priceD7Chunk171_checked : compactChargeCheck geometryD7Chunk171 priceD7Chunk171 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk171_ledger).1

theorem priceD7Chunk171_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk171) 9330821018910720000000000000000 11505172503249180 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk171_ledger).2

end Goldbach.DS6.Finite
