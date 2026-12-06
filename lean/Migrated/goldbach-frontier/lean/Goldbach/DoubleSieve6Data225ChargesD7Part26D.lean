import Goldbach.DoubleSieve6Data225GeometryD7Part26D
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part74

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk129 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨13971414756960000000, 0⟩, ⟨13971415177480000000, 0⟩)
  | .score2 => (⟨0, 69857043054574332922⟩, ⟨0, 69857040951975321144⟩)
  | .score3 => (⟨83828488541760000000, 0⟩, ⟨83828491064880000000, 0⟩)
  | .score4 => (⟨309394703150844553368, 0⟩, ⟨309394712463191429634, 0⟩)
  | .residual1 => (⟨13971414756960000000, 0⟩, ⟨13971415177480000000, 0⟩)
  | .residual2 => (⟨69857040951975321144, 0⟩, ⟨69857043054574332922, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨6985707378480000000, 0⟩, ⟨6985707588740000000, 0⟩)

def priceD7Chunk129_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk147 compactSamplesD7Chunk147_checked ⟨0, by decide⟩]

theorem priceD7Chunk129_ledger : (compactLinkedCheck geometryD7Chunk129 priceD7Chunk129_scores priceD7Chunk129 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk129) 9330821018910720000000000000000 390437388696600) = true := by decide +kernel

theorem priceD7Chunk129_checked : compactChargeCheck geometryD7Chunk129 priceD7Chunk129 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk129_ledger).1

theorem priceD7Chunk129_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk129) 9330821018910720000000000000000 390437388696600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk129_ledger).2

def priceD7Chunk130 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨8045516400000000, 0⟩, ⟨8045516480000000, 0⟩)
  | .score2 => (⟨0, 42015455865358128⟩, ⟨0, 42015455447580540⟩)
  | .score3 => (⟨50284477500000000, 0⟩, ⟨50284478000000000, 0⟩)
  | .score4 => (⟨178062888245195100, 0⟩, ⟨178062890015750320, 0⟩)
  | .residual1 => (⟨8045516400000000, 0⟩, ⟨8045516480000000, 0⟩)
  | .residual2 => (⟨42015455447580540, 0⟩, ⟨42015455865358128, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨4022758200000000, 0⟩, ⟨4022758240000000, 0⟩)

def priceD7Chunk130_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk148 compactSamplesD7Chunk148_checked ⟨0, by decide⟩]

theorem priceD7Chunk130_ledger : (compactLinkedCheck geometryD7Chunk130 priceD7Chunk130_scores priceD7Chunk130 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk130) 9330821018910720000000000000000 224990861760) = true := by decide +kernel

theorem priceD7Chunk130_checked : compactChargeCheck geometryD7Chunk130 priceD7Chunk130 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk130_ledger).1

theorem priceD7Chunk130_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk130) 9330821018910720000000000000000 224990861760 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk130_ledger).2

end Goldbach.DS6.Finite
