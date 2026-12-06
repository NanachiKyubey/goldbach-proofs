import Goldbach.DoubleSieve6Data225GeometryD6Part52
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part110
import Goldbach.DoubleSieve6Data225SamplesD6Part111

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk256 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2908925116189084800000000⟩, ⟨0, 2908924080497625960000000⟩)
  | .score2 => (⟨0, 1149204546039065383866240⟩, ⟨0, 1149204136877163563567448⟩)
  | .score3 => (⟨969641295523117975608312, 0⟩, ⟨969641640753581240242560, 0⟩)
  | .score4 => (⟨1292854920638183054629092, 0⟩, ⟨1292855380945417540848960, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1149204136877163563567448, 0⟩, ⟨1149204546039065383866240, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨323213786721958440000000, 0⟩, ⟨323213901798787200000000, 0⟩)

def priceD6Chunk256_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk219 compactSamplesD6Chunk219_checked ⟨1, by decide⟩]

theorem priceD6Chunk256_ledger : (compactLinkedCheck geometryD6Chunk256 priceD6Chunk256_scores priceD6Chunk256 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk256) 146932807680000000000000 4812602064300) = true := by decide +kernel

theorem priceD6Chunk256_checked : compactChargeCheck geometryD6Chunk256 priceD6Chunk256 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk256_ledger).1

theorem priceD6Chunk256_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk256) 146932807680000000000000 4812602064300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk256_ledger).2

def priceD6Chunk257 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 4325891143979288340000000⟩, ⟨0, 4325889463499980080000000⟩)
  | .score2 => (⟨0, 1708993380635373707810892⟩, ⟨0, 1708992716742566763706704⟩)
  | .score3 => (⟨1441963058369116393333776, 0⟩, ⟨1441963618528848469349148, 0⟩)
  | .score4 => (⟨1922617202875255096668216, 0⟩, ⟨1922617949754816952722018, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1708992716742566763706704, 0⟩, ⟨1708993380635373707810892, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨480654384833331120000000, 0⟩, ⟨480654571553254260000000, 0⟩)

def priceD6Chunk257_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk220 compactSamplesD6Chunk220_checked ⟨0, by decide⟩]

theorem priceD6Chunk257_ledger : (compactLinkedCheck geometryD6Chunk257 priceD6Chunk257_scores priceD6Chunk257 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk257) 146932807680000000000000 7184439169200) = true := by decide +kernel

theorem priceD6Chunk257_checked : compactChargeCheck geometryD6Chunk257 priceD6Chunk257 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk257_ledger).1

theorem priceD6Chunk257_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk257) 146932807680000000000000 7184439169200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk257_ledger).2

def priceD6Chunk258 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 5476130070411603600000000⟩, ⟨0, 5476127936019249780000000⟩)
  | .score2 => (⟨0, 2163408585733141434301680⟩, ⟨0, 2163407742516730537347564⟩)
  | .score3 => (⟨1825375856981351348461116, 0⟩, ⟨1825376568445421857519920, 0⟩)
  | .score4 => (⟨2433834212309715989613906, 0⟩, ⟨2433835160928373901319720, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2163407742516730537347564, 0⟩, ⟨2163408585733141434301680, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨608458659557694420000000, 0⟩, ⟨608458896712400400000000, 0⟩)

def priceD6Chunk258_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk220 compactSamplesD6Chunk220_checked ⟨1, by decide⟩]

theorem priceD6Chunk258_ledger : (compactLinkedCheck geometryD6Chunk258 priceD6Chunk258_scores priceD6Chunk258 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk258) 146932807680000000000000 9035319259350) = true := by decide +kernel

theorem priceD6Chunk258_checked : compactChargeCheck geometryD6Chunk258 priceD6Chunk258 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk258_ledger).1

theorem priceD6Chunk258_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk258) 146932807680000000000000 9035319259350 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk258_ledger).2

def priceD6Chunk259 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1320421451359874720000000⟩, ⟨0, 1320420451102995870000000⟩)
  | .score2 => (⟨0, 505878670321836156183432⟩, ⟨0, 505878293929627940211968⟩)
  | .score3 => (⟨386919413377167727736192, 0⟩, ⟨386919683444454745666408, 0⟩)
  | .score4 => (⟨546215872956940838681340, 0⟩, ⟨546216292426210152628548, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨505878293929627940211968, 0⟩, ⟨505878670321836156183432, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨142278324411319040000000, 0⟩, ⟨142278430271667960000000, 0⟩)

def priceD6Chunk259_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk221 compactSamplesD6Chunk221_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk221 compactSamplesD6Chunk221_checked ⟨1, by decide⟩]

theorem priceD6Chunk259_ledger : (compactLinkedCheck geometryD6Chunk259 priceD6Chunk259_scores priceD6Chunk259 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk259) 146932807680000000000000 2133235242000) = true := by decide +kernel

theorem priceD6Chunk259_checked : compactChargeCheck geometryD6Chunk259 priceD6Chunk259 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk259_ledger).1

theorem priceD6Chunk259_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk259) 146932807680000000000000 2133235242000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk259_ledger).2

end Goldbach.DS6.Finite
