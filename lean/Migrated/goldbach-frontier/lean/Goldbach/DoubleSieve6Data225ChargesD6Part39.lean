import Goldbach.DoubleSieve6Data225GeometryD6Part39
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part81

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk191 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1267309830617690420000000⟩, ⟨0, 1267307907755406550000000⟩)
  | .score2 => (⟨0, 728910007388583636639848⟩, ⟨0, 728908901428914042843820⟩)
  | .score3 => (⟨397586784650261601918380, 0⟩, ⟨397587387901159107312232, 0⟩)
  | .score4 => (⟨762041116088680246360850, 0⟩, ⟨762042272319231573378940, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨728908901428914042843820, 0⟩, ⟨728910007388583636639848, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨149095047971224300000000, 0⟩, ⟨149095274190316520000000, 0⟩)

def priceD6Chunk191_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk162 compactSamplesD6Chunk162_checked ⟨0, by decide⟩]

theorem priceD6Chunk191_ledger : (compactLinkedCheck geometryD6Chunk191 priceD6Chunk191_scores priceD6Chunk191 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk191) 146932807680000000000000 2216892888000) = true := by decide +kernel

theorem priceD6Chunk191_checked : compactChargeCheck geometryD6Chunk191 priceD6Chunk191 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk191_ledger).1

theorem priceD6Chunk191_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk191) 146932807680000000000000 2216892888000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk191_ledger).2

end Goldbach.DS6.Finite
