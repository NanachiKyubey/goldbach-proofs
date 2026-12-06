import Goldbach.DoubleSieve6Data225GeometryD6Part36B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part77
import Goldbach.DoubleSieve6Data225SamplesD6Part78

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk177 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 411530345525496400000000⟩, ⟨0, 411530105732996180000000⟩)
  | .score2 => (⟨0, 287417931565320818386480⟩, ⟨0, 287417764091244684092876⟩)
  | .score3 => (⟨229602912622722522665602, 0⟩, ⟨229603047604089804153734, 0⟩)
  | .score4 => (⟨310719191191901704863518, 0⟩, ⟨310719371446608322153124, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨287417764091244684092876, 0⟩, ⟨287417931565320818386480, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨58790015104713740000000, 0⟩, ⟨58790049360785200000000, 0⟩)

def priceD6Chunk177_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk154 compactSamplesD6Chunk154_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk155 compactSamplesD6Chunk155_checked ⟨0, by decide⟩]

theorem priceD6Chunk177_ledger : (compactLinkedCheck geometryD6Chunk177 priceD6Chunk177_scores priceD6Chunk177 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk177) 146932807680000000000000 866726574480) = true := by decide +kernel

theorem priceD6Chunk177_checked : compactChargeCheck geometryD6Chunk177 priceD6Chunk177 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk177_ledger).1

theorem priceD6Chunk177_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk177) 146932807680000000000000 866726574480 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk177_ledger).2

def priceD6Chunk178 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 160390582732628360000000⟩, ⟨0, 160390557769612800000000⟩)
  | .score2 => (⟨0, 112018785571457765440952⟩, ⟨0, 112018768136976017256960⟩)
  | .score3 => (⟨80195278884806400000000, 0⟩, ⟨80195291366314180000000, 0⟩)
  | .score4 => (⟨127294055534306813218560, 0⟩, ⟨127294075346218020378372, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨112018768136976017256960, 0⟩, ⟨112018785571457765440952, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨22912936824230400000000, 0⟩, ⟨22912940390375480000000, 0⟩)

def priceD6Chunk178_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk155 compactSamplesD6Chunk155_checked ⟨1, by decide⟩]

theorem priceD6Chunk178_ledger : (compactLinkedCheck geometryD6Chunk178 priceD6Chunk178_scores priceD6Chunk178 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk178) 146932807680000000000000 339025317570) = true := by decide +kernel

theorem priceD6Chunk178_checked : compactChargeCheck geometryD6Chunk178 priceD6Chunk178 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk178_ledger).1

theorem priceD6Chunk178_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk178) 146932807680000000000000 339025317570 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk178_ledger).2

def priceD6Chunk179 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1026163344559782240000000⟩, ⟨0, 1026163025707549940000000⟩)
  | .score2 => (⟨0, 716685292222882562839968⟩, ⟨0, 716685069532502426648108⟩)
  | .score3 => (⟨610811315052941386118572, 0⟩, ⟨610811504845933766097312, 0⟩)
  | .score4 => (⟨749261655606086102865490, 0⟩, ⟨749261888418753760685040, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨716685069532502426648108, 0⟩, ⟨716685292222882562839968, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨146594717958221420000000, 0⟩, ⟨146594763508540320000000, 0⟩)

def priceD6Chunk179_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk156 compactSamplesD6Chunk156_checked ⟨0, by decide⟩]

theorem priceD6Chunk179_ledger : (compactLinkedCheck geometryD6Chunk179 priceD6Chunk179_scores priceD6Chunk179 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk179) 146932807680000000000000 2160054826200) = true := by decide +kernel

theorem priceD6Chunk179_checked : compactChargeCheck geometryD6Chunk179 priceD6Chunk179 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk179_ledger).1

theorem priceD6Chunk179_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk179) 146932807680000000000000 2160054826200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk179_ledger).2

end Goldbach.DS6.Finite
