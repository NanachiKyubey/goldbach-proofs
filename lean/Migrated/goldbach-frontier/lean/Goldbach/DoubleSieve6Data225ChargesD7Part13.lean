import Goldbach.DoubleSieve6Data225GeometryD7Part13
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part35
import Goldbach.DoubleSieve6Data225SamplesD7Part36

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk061 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨5304798845160000000, 0⟩, ⟨5304802321200000000, 0⟩)
  | .score2 => (⟨0, 7073167746802864920⟩, ⟨0, 7073163112178834220⟩)
  | .score3 => (⟨15914494900470000000, 0⟩, ⟨15914505328500000000, 0⟩)
  | .score4 => (⟨41967185989007974432, 0⟩, ⟨41967213488029336336, 0⟩)
  | .residual1 => (⟨5304798845160000000, 0⟩, ⟨5304802321200000000, 0⟩)
  | .residual2 => (⟨7073163112178834220, 0⟩, ⟨7073167746802864920, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨795726384440000000, 0⟩, ⟨795726905840000000, 0⟩)

def priceD7Chunk061_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk070 compactSamplesD7Chunk070_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk071 compactSamplesD7Chunk071_checked ⟨0, by decide⟩]

theorem priceD7Chunk061_ledger : (compactLinkedCheck geometryD7Chunk061 priceD7Chunk061_scores priceD7Chunk061 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk061) 9330821018910720000000000000000 44827092576000) = true := by decide +kernel

theorem priceD7Chunk061_checked : compactChargeCheck geometryD7Chunk061 priceD7Chunk061 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk061_ledger).1

theorem priceD7Chunk061_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk061) 9330821018910720000000000000000 44827092576000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk061_ledger).2

def priceD7Chunk062 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨883922094600000000, 0⟩, ⟨883922228000000000, 0⟩)
  | .score2 => (⟨0, 491067457572651400⟩, ⟨0, 491067383461607730⟩)
  | .score3 => (⟨1988824712850000000, 0⟩, ⟨1988825013000000000, 0⟩)
  | .score4 => (⟨4694607555403994514, 0⟩, ⟨4694608263906080520, 0⟩)
  | .residual1 => (⟨883922094600000000, 0⟩, ⟨883922228000000000, 0⟩)
  | .residual2 => (⟨491067383461607730, 0⟩, ⟨491067457572651400, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨88392209460000000, 0⟩, ⟨88392222800000000, 0⟩)

def priceD7Chunk062_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk072 compactSamplesD7Chunk072_checked ⟨0, by decide⟩]

theorem priceD7Chunk062_ledger : (compactLinkedCheck geometryD7Chunk062 priceD7Chunk062_scores priceD7Chunk062 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk062) 9330821018910720000000000000000 4980788064000) = true := by decide +kernel

theorem priceD7Chunk062_checked : compactChargeCheck geometryD7Chunk062 priceD7Chunk062 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk062_ledger).1

theorem priceD7Chunk062_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk062) 9330821018910720000000000000000 4980788064000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk062_ledger).2

end Goldbach.DS6.Finite
