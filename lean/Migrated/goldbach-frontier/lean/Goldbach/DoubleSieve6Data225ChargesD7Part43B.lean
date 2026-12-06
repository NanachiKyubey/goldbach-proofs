import Goldbach.DoubleSieve6Data225GeometryD7Part43B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part119
import Goldbach.DoubleSieve6Data225SamplesD7Part120

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk214 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1105734186405340000000⟩, ⟨0, 1105733775975040000000⟩)
  | .score2 => (⟨0, 2334305941465446356642⟩, ⟨0, 2334305060710075948372⟩)
  | .score3 => (⟨2150000270035206536380, 0⟩, ⟨2150001094295921151970, 0⟩)
  | .score4 => (⟨10677564927405377202744, 0⟩, ⟨10677568995637162624954, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2334305060710075948372, 0⟩, ⟨2334305941465446356642, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨294858240781720000000, 0⟩, ⟨294858353088180000000, 0⟩)

def priceD7Chunk214_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk237 compactSamplesD7Chunk237_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk238 compactSamplesD7Chunk238_checked ⟨0, by decide⟩]

theorem priceD7Chunk214_ledger : (compactLinkedCheck geometryD7Chunk214 priceD7Chunk214_scores priceD7Chunk214 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk214) 9330821018910720000000000000000 16293388987713600) = true := by decide +kernel

theorem priceD7Chunk214_checked : compactChargeCheck geometryD7Chunk214 priceD7Chunk214 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk214_ledger).1

theorem priceD7Chunk214_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk214) 9330821018910720000000000000000 16293388987713600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk214_ledger).2

def priceD7Chunk215 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 491207882799860000000⟩, ⟨0, 491207750704640000000⟩)
  | .score2 => (⟨0, 709519154222856684818⟩, ⟨0, 709518958531310738512⟩)
  | .score3 => (⟨354755524605254347760, 0⟩, ⟨354755628967624582730, 0⟩)
  | .score4 => (⟨2341238298575625354464, 0⟩, ⟨2341238964037458555366, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨709518958531310738512, 0⟩, ⟨709519154222856684818, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨65493753913440000000, 0⟩, ⟨65493772503620000000, 0⟩)

def priceD7Chunk215_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk239 compactSamplesD7Chunk239_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk240 compactSamplesD7Chunk240_checked ⟨0, by decide⟩]

theorem priceD7Chunk215_ledger : (compactLinkedCheck geometryD7Chunk215 priceD7Chunk215_scores priceD7Chunk215 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk215) 9330821018910720000000000000000 3620753108380800) = true := by decide +kernel

theorem priceD7Chunk215_checked : compactChargeCheck geometryD7Chunk215 priceD7Chunk215 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk215_ledger).1

theorem priceD7Chunk215_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk215) 9330821018910720000000000000000 3620753108380800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk215_ledger).2

end Goldbach.DS6.Finite
