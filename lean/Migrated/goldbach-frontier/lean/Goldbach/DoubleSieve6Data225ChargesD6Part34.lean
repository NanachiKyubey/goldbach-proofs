import Goldbach.DoubleSieve6Data225GeometryD6Part34
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part74
import Goldbach.DoubleSieve6Data225SamplesD6Part75

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk166 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1215050456079262920000000⟩, ⟨0, 1215050212769219160000000⟩)
  | .score2 => (⟨0, 583656070358352493632428⟩, ⟨0, 583655949470984366594104⟩)
  | .score3 => (⟨117269175279648328405134, 0⟩, ⟨117269207279543490215028, 0⟩)
  | .score4 => (⟨1213537014866404905137378, 0⟩, ⟨1213537256547745623023666, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨583655949470984366594104, 0⟩, ⟨583656070358352493632428, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨1963526033068526, 0⟩, ⟨1963526606801742, 0⟩)
  | .rough => (⟨202508368794869860000000, 0⟩, ⟨202508409346543820000000, 0⟩)

def priceD6Chunk166_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk147 compactSamplesD6Chunk147_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk147 compactSamplesD6Chunk147_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk148 compactSamplesD6Chunk148_checked ⟨0, by decide⟩]

theorem priceD6Chunk166_ledger : (compactLinkedCheck geometryD6Chunk166 priceD6Chunk166_scores priceD6Chunk166 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk166) 146932807680000000000000 2740834680600) = true := by decide +kernel

theorem priceD6Chunk166_checked : compactChargeCheck geometryD6Chunk166 priceD6Chunk166 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk166_ledger).1

theorem priceD6Chunk166_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk166) 146932807680000000000000 2740834680600 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk166_ledger).2

def priceD6Chunk167 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2271791404807433900000000⟩, ⟨0, 2271790836676969820000000⟩)
  | .score2 => (⟨0, 1058698131250832860202644⟩, ⟨0, 1058697822396324088074362⟩)
  | .score3 => (⟨378414960653060964845888, 0⟩, ⟨378415075584402851459558, 0⟩)
  | .score4 => (⟨2038603942078808155931808, 0⟩, ⟨2038604406198903699088762, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1058697822396324088074362, 0⟩, ⟨1058698131250832860202644, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨372505116357216280000000, 0⟩, ⟨372505204001601540000000, 0⟩)

def priceD6Chunk167_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk148 compactSamplesD6Chunk148_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk149 compactSamplesD6Chunk149_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk149 compactSamplesD6Chunk149_checked ⟨1, by decide⟩]

theorem priceD6Chunk167_ledger : (compactLinkedCheck geometryD6Chunk167 priceD6Chunk167_scores priceD6Chunk167 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk167) 146932807680000000000000 4983309825300) = true := by decide +kernel

theorem priceD6Chunk167_checked : compactChargeCheck geometryD6Chunk167 priceD6Chunk167 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk167_ledger).1

theorem priceD6Chunk167_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk167) 146932807680000000000000 4983309825300 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk167_ledger).2

def priceD6Chunk168 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2695203722260636720000000⟩, ⟨0, 2695200788172982880000000⟩)
  | .score2 => (⟨0, 1711239902425033006535280⟩, ⟨0, 1711238039512842364305120⟩)
  | .score3 => (⟨513371565865326319176272, 0⟩, ⟨513372124739151173996968, 0⟩)
  | .score4 => (⟨2043554410054019432321104, 0⟩, ⟨2043556634737163931665576, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1711238039512842364305120, 0⟩, ⟨1711239902425033006535280, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨385028684024711840000000, 0⟩, ⟨385029103180090960000000, 0⟩)

def priceD6Chunk168_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk150 compactSamplesD6Chunk150_checked ⟨0, by decide⟩]

theorem priceD6Chunk168_ledger : (compactLinkedCheck geometryD6Chunk168 priceD6Chunk168_scores priceD6Chunk168 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk168) 146932807680000000000000 5443481755800) = true := by decide +kernel

theorem priceD6Chunk168_checked : compactChargeCheck geometryD6Chunk168 priceD6Chunk168 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk168_ledger).1

theorem priceD6Chunk168_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk168) 146932807680000000000000 5443481755800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk168_ledger).2

end Goldbach.DS6.Finite
