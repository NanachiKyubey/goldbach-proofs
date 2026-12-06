import Goldbach.DoubleSieve6Data225GeometryD7Part49
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part143
import Goldbach.DoubleSieve6Data225SamplesD7Part144
import Goldbach.DoubleSieve6Data225SamplesD7Part145
import Goldbach.DoubleSieve6Data225SamplesD7Part146

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk241 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 224983038690040000000⟩, ⟨0, 224983027582820000000⟩)
  | .score2 => (⟨0, 249906170079239115552⟩, ⟨0, 249906160030076248746⟩)
  | .score3 => (⟨580168278502149369570, 0⟩, ⟨580168300622735331120, 0⟩)
  | .score4 => (⟨4017754437959964986782, 0⟩, ⟨4017754594902231386024, 0⟩)
  | .residual1 => (⟨24960870743120000000, 0⟩, ⟨24960871535560000000, 0⟩)
  | .residual2 => (⟨249906160030076248746, 0⟩, ⟨249906170079239115552, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨108275503782580000000, 0⟩, ⟨108275508013280000000, 0⟩)

def priceD7Chunk241_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk286 compactSamplesD7Chunk286_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk287 compactSamplesD7Chunk287_checked ⟨0, by decide⟩]

theorem priceD7Chunk241_ledger : (compactLinkedCheck geometryD7Chunk241 priceD7Chunk241_scores priceD7Chunk241 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk241) 9330821018910720000000000000000 5883723801118800) = true := by decide +kernel

theorem priceD7Chunk241_checked : compactChargeCheck geometryD7Chunk241 priceD7Chunk241 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk241_ledger).1

theorem priceD7Chunk241_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk241) 9330821018910720000000000000000 5883723801118800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk241_ledger).2

def priceD7Chunk242 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 229640092161780000000⟩, ⟨0, 229640085400800000000⟩)
  | .score2 => (⟨0, 115934239378976558190⟩, ⟨0, 115934235964346284520⟩)
  | .score3 => (⟨465968199769525769320, 0⟩, ⟨465968213496411923790, 0⟩)
  | .score4 => (⟨3891679338102829509000, 0⟩, ⟨3891679452725106291750, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨115934235964346284520, 0⟩, ⟨115934239378976558190, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨104341245384080000000, 0⟩, ⟨104341248457260000000, 0⟩)

def priceD7Chunk242_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk288 compactSamplesD7Chunk288_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk289 compactSamplesD7Chunk289_checked ⟨0, by decide⟩]

theorem priceD7Chunk242_ledger : (compactLinkedCheck geometryD7Chunk242 priceD7Chunk242_scores priceD7Chunk242 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk242) 9330821018910720000000000000000 5657426731845000) = true := by decide +kernel

theorem priceD7Chunk242_checked : compactChargeCheck geometryD7Chunk242 priceD7Chunk242 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk242_ledger).1

theorem priceD7Chunk242_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk242) 9330821018910720000000000000000 5657426731845000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk242_ledger).2

def priceD7Chunk243 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 996940779704860000000⟩, ⟨0, 996940689298340000000⟩)
  | .score2 => (⟨0, 221541491821882022754⟩, ⟨0, 221541471731626689806⟩)
  | .score3 => (⟨344232357075574183452, 0⟩, ⟨344232387915677766108, 0⟩)
  | .score4 => (⟨7270291992256974132406, 0⟩, ⟨7270292656808888267194, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨221541471731626689806, 0⟩, ⟨221541491821882022754, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨196527619043820000000, 0⟩, ⟨196527636956020000000, 0⟩)

def priceD7Chunk243_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk290 compactSamplesD7Chunk290_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk291 compactSamplesD7Chunk291_checked ⟨0, by decide⟩]

theorem priceD7Chunk243_ledger : (compactLinkedCheck geometryD7Chunk243 priceD7Chunk243_scores priceD7Chunk243 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk243) 9330821018910720000000000000000 10575071079615000) = true := by decide +kernel

theorem priceD7Chunk243_checked : compactChargeCheck geometryD7Chunk243 priceD7Chunk243 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk243_ledger).1

theorem priceD7Chunk243_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk243) 9330821018910720000000000000000 10575071079615000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk243_ledger).2

end Goldbach.DS6.Finite
