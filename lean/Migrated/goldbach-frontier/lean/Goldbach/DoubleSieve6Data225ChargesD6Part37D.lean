import Goldbach.DoubleSieve6Data225GeometryD6Part37D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part79

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk184 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 8381477803678073760000000⟩, ⟨0, 8381471458044003840000000⟩)
  | .score2 => (⟨0, 4889193848874612352353144⟩, ⟨0, 4889190147255901598599296⟩)
  | .score3 => (⟨1746139817246905316299968, 0⟩, ⟨1746141139253950336016052, 0⟩)
  | .score4 => (⟨5122008670817976651815904, 0⟩, ⟨5122012548704203511715906, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4889190147255901598599296, 0⟩, ⟨4889193848874612352353144, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1047683932255500480000000, 0⟩, ⟨1047684725459759220000000, 0⟩)

def priceD6Chunk184_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk158 compactSamplesD6Chunk158_checked ⟨1, by decide⟩]

theorem priceD6Chunk184_ledger : (compactLinkedCheck geometryD6Chunk184 priceD6Chunk184_scores priceD6Chunk184 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk184) 146932807680000000000000 15013220347080) = true := by decide +kernel

theorem priceD6Chunk184_checked : compactChargeCheck geometryD6Chunk184 priceD6Chunk184 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk184_ledger).1

theorem priceD6Chunk184_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk184) 146932807680000000000000 15013220347080 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk184_ledger).2

end Goldbach.DS6.Finite
