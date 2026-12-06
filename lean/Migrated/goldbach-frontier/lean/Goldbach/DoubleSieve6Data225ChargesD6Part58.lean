import Goldbach.DoubleSieve6Data225GeometryD6Part58
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part120
import Goldbach.DoubleSieve6Data225SamplesD6Part121

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk286 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1318120299320934000000000⟩, ⟨0, 1318119802922399600000000⟩)
  | .score2 => (⟨0, 292915460967726527441400⟩, ⟨0, 292915350657001776151160⟩)
  | .score3 => (⟨385035978075127888793712, 0⟩, ⟨385036138947296734908552, 0⟩)
  | .score4 => (⟨386535566937040623804936, 0⟩, ⟨386535719381404925242536, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨292915350657001776151160, 0⟩, ⟨292915460967726527441400, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨131811980292239960000000, 0⟩, ⟨131812029932093400000000, 0⟩)

def priceD6Chunk286_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk239 compactSamplesD6Chunk239_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk239 compactSamplesD6Chunk239_checked ⟨1, by decide⟩]

theorem priceD6Chunk286_ledger : (compactLinkedCheck geometryD6Chunk286 priceD6Chunk286_scores priceD6Chunk286 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk286) 146932807680000000000000 2024826837030) = true := by decide +kernel

theorem priceD6Chunk286_checked : compactChargeCheck geometryD6Chunk286 priceD6Chunk286 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk286_ledger).1

theorem priceD6Chunk286_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk286) 146932807680000000000000 2024826837030 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk286_ledger).2

def priceD6Chunk287 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1531698446331342000000000⟩, ⟨0, 1531697534562240000000000⟩)
  | .score2 => (⟨0, 340377245310488115058200⟩, ⟨0, 340377042695243553504000⟩)
  | .score3 => (⟨441023119916199591481734, 0⟩, ⟨441023366271561289276434, 0⟩)
  | .score4 => (⟨446392952421892880050312, 0⟩, ⟨446393211137408169413312, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨340377042695243553504000, 0⟩, ⟨340377245310488115058200, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨153169753456224000000000, 0⟩, ⟨153169844633134200000000, 0⟩)

def priceD6Chunk287_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk240 compactSamplesD6Chunk240_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk240 compactSamplesD6Chunk240_checked ⟨1, by decide⟩]

theorem priceD6Chunk287_ledger : (compactLinkedCheck geometryD6Chunk287 priceD6Chunk287_scores priceD6Chunk287 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk287) 146932807680000000000000 2365452529650) = true := by decide +kernel

theorem priceD6Chunk287_checked : compactChargeCheck geometryD6Chunk287 priceD6Chunk287 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk287_ledger).1

theorem priceD6Chunk287_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk287) 146932807680000000000000 2365452529650 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk287_ledger).2

def priceD6Chunk288 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 622622672334100200000000⟩, ⟨0, 622622400654337400000000⟩)
  | .score2 => (⟨0, 138360517753695648054420⟩, ⟨0, 138360457380448231136540⟩)
  | .score3 => (⟨136266665819312322068640, 0⟩, ⟨136266728674188216580422, 0⟩)
  | .score4 => (⟨162819297120837111236100, 0⟩, ⟨162819369637913864577236, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨138360457380448231136540, 0⟩, ⟨138360517753695648054420, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨62262240065433740000000, 0⟩, ⟨62262267233410020000000, 0⟩)

def priceD6Chunk288_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk241 compactSamplesD6Chunk241_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk241 compactSamplesD6Chunk241_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk242 compactSamplesD6Chunk242_checked ⟨0, by decide⟩]

theorem priceD6Chunk288_ledger : (compactLinkedCheck geometryD6Chunk288 priceD6Chunk288_scores priceD6Chunk288 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk288) 146932807680000000000000 956532002220) = true := by decide +kernel

theorem priceD6Chunk288_checked : compactChargeCheck geometryD6Chunk288 priceD6Chunk288 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk288_ledger).1

theorem priceD6Chunk288_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk288) 146932807680000000000000 956532002220 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk288_ledger).2

end Goldbach.DS6.Finite
