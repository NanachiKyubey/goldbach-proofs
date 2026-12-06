import Goldbach.DoubleSieve6Data225GeometryD6Part46
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part97
import Goldbach.DoubleSieve6Data225SamplesD6Part98
import Goldbach.DoubleSieve6Data225SamplesD6Part99

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk226 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 992126110409271600000000⟩, ⟨0, 992125953277202250000000⟩)
  | .score2 => (⟨0, 417549744350390910988484⟩, ⟨0, 417549678616870590841404⟩)
  | .score3 => (⟨357714515467187782607940, 0⟩, ⟨357714570332309222419424, 0⟩)
  | .score4 => (⟨431613091731113610877818, 0⟩, ⟨431613158989716743357088, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨417549678616870590841404, 0⟩, ⟨417549744350390910988484, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨132283460436960300000000, 0⟩, ⟨132283481387902880000000, 0⟩)

def priceD6Chunk226_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk194 compactSamplesD6Chunk194_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk195 compactSamplesD6Chunk195_checked ⟨0, by decide⟩]

theorem priceD6Chunk226_ledger : (compactLinkedCheck geometryD6Chunk226 priceD6Chunk226_scores priceD6Chunk226 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk226) 146932807680000000000000 1861596459000) = true := by decide +kernel

theorem priceD6Chunk226_checked : compactChargeCheck geometryD6Chunk226 priceD6Chunk226 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk226_ledger).1

theorem priceD6Chunk226_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk226) 146932807680000000000000 1861596459000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk226_ledger).2

def priceD6Chunk227 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 462791038183500900000000⟩, ⟨0, 462790518169522950000000⟩)
  | .score2 => (⟨0, 207842765108652353470104⟩, ⟨0, 207842529833234585107116⟩)
  | .score3 => (⟨225679615252026405479388, 0⟩, ⟨225679876637044188439976, 0⟩)
  | .score4 => (⟨214861349773256126522946, 0⟩, ⟨214861595996710410671116, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨207842529833234585107116, 0⟩, ⟨207842765108652353470104, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨61705402422603060000000, 0⟩, ⟨61705471757800120000000, 0⟩)

def priceD6Chunk227_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk195 compactSamplesD6Chunk195_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk196 compactSamplesD6Chunk196_checked ⟨0, by decide⟩]

theorem priceD6Chunk227_ledger : (compactLinkedCheck geometryD6Chunk227 priceD6Chunk227_scores priceD6Chunk227 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk227) 146932807680000000000000 878192355600) = true := by decide +kernel

theorem priceD6Chunk227_checked : compactChargeCheck geometryD6Chunk227 priceD6Chunk227 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk227_ledger).1

theorem priceD6Chunk227_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk227) 146932807680000000000000 878192355600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk227_ledger).2

def priceD6Chunk228 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 514899217255308740000000⟩, ⟨0, 514899136894211320000000⟩)
  | .score2 => (⟨0, 244080262105691295424344⟩, ⟨0, 244080224009583379705808⟩)
  | .score3 => (⟨308861024491841015521944, 0⟩, ⟨308861072704615552588100, 0⟩)
  | .score4 => (⟨249434597602389373946908, 0⟩, ⟨249434636532603295852634, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨244080224009583379705808, 0⟩, ⟨244080262105691295424344, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨68650312922390280000000, 0⟩, ⟨68650323637059500000000, 0⟩)

def priceD6Chunk228_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk196 compactSamplesD6Chunk196_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk197 compactSamplesD6Chunk197_checked ⟨0, by decide⟩]

theorem priceD6Chunk228_ledger : (compactLinkedCheck geometryD6Chunk228 priceD6Chunk228_scores priceD6Chunk228 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk228) 146932807680000000000000 984041832600) = true := by decide +kernel

theorem priceD6Chunk228_checked : compactChargeCheck geometryD6Chunk228 priceD6Chunk228 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk228_ledger).1

theorem priceD6Chunk228_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk228) 146932807680000000000000 984041832600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk228_ledger).2

def priceD6Chunk229 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 789391939312353280000000⟩, ⟨0, 789391540679709120000000⟩)
  | .score2 => (⟨0, 328913176481490647941120⟩, ⟨0, 328913010384622020048480⟩)
  | .score3 => (⟨296021808020102403007272, 0⟩, ⟨296021957507333997191168, 0⟩)
  | .score4 => (⟨370223004458730925379940, 0⟩, ⟨370223191416618856591360, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨328913010384622020048480, 0⟩, ⟨328913176481490647941120, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨98673942584963640000000, 0⟩, ⟨98673992414044160000000, 0⟩)

def priceD6Chunk229_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk197 compactSamplesD6Chunk197_checked ⟨1, by decide⟩]

theorem priceD6Chunk229_ledger : (compactLinkedCheck geometryD6Chunk229 priceD6Chunk229_scores priceD6Chunk229 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk229) 146932807680000000000000 1416601928700) = true := by decide +kernel

theorem priceD6Chunk229_checked : compactChargeCheck geometryD6Chunk229 priceD6Chunk229 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk229_ledger).1

theorem priceD6Chunk229_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk229) 146932807680000000000000 1416601928700 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk229_ledger).2

end Goldbach.DS6.Finite
