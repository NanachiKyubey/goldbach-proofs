import Goldbach.DoubleSieve6Data225GeometryD7Part14B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part39

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk067 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 455150451730650000000⟩, ⟨0, 455150164316770000000⟩)
  | .score2 => (⟨0, 1369341175987159765050⟩, ⟨0, 1369340311289214420290⟩)
  | .score3 => (⟨665219470924510000000, 0⟩, ⟨665219890990950000000, 0⟩)
  | .score4 => (⟨3610079231656263407390, 0⟩, ⟨3610081511314627664550, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1369340311289214420290, 0⟩, ⟨1369341175987159765050, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨70023102202580000000, 0⟩, ⟨70023146420100000000, 0⟩)

def priceD7Chunk067_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk077 compactSamplesD7Chunk077_checked ⟨0, by decide⟩]

theorem priceD7Chunk067_ledger : (compactLinkedCheck geometryD7Chunk067 priceD7Chunk067_scores priceD7Chunk067 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk067) 9330821018910720000000000000000 3919908327741000) = true := by decide +kernel

theorem priceD7Chunk067_checked : compactChargeCheck geometryD7Chunk067 priceD7Chunk067 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk067_ledger).1

theorem priceD7Chunk067_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk067) 9330821018910720000000000000000 3919908327741000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk067_ledger).2

def priceD7Chunk068 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 620432514042120000000⟩, ⟨0, 620431996007160000000⟩)
  | .score2 => (⟨0, 2420452073801865952680⟩, ⟨0, 2420450052826554609240⟩)
  | .score3 => (⟨1516611545795280000000, 0⟩, ⟨1516612812102960000000, 0⟩)
  | .score4 => (⟨7138796391756901781496, 0⟩, ⟨7138802352355528305672, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2420450052826554609240, 0⟩, ⟨2420452073801865952680, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨137873776890480000000, 0⟩, ⟨137873892009360000000, 0⟩)

def priceD7Chunk068_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk078 compactSamplesD7Chunk078_checked ⟨0, by decide⟩]

theorem priceD7Chunk068_ledger : (compactLinkedCheck geometryD7Chunk068 priceD7Chunk068_scores priceD7Chunk068 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk068) 9330821018910720000000000000000 7708453583323500) = true := by decide +kernel

theorem priceD7Chunk068_checked : compactChargeCheck geometryD7Chunk068 priceD7Chunk068 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk068_ledger).1

theorem priceD7Chunk068_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk068) 9330821018910720000000000000000 7708453583323500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk068_ledger).2

end Goldbach.DS6.Finite
