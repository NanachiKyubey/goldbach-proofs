import Goldbach.DoubleSieve6Data225GeometryD6Part12
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part26
import Goldbach.DoubleSieve6Data225SamplesD6Part27

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk056 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 279039814533873770000000⟩, ⟨0, 279039571954152880000000⟩)
  | .score2 => (⟨0, 265421822207731551662680⟩, ⟨0, 265421590410291491369796⟩)
  | .score3 => (⟨224681684766092690000000, 0⟩, ⟨224681887220788780000000, 0⟩)
  | .score4 => (⟨268807835223101225063708, 0⟩, ⟨268808067851635064508636, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨265421590410291491369796, 0⟩, ⟨265421822207731551662680, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨35310016734665740, 0⟩, ⟨35310052184577640, 0⟩)
  | .rough => (⟨42929164916023520000000, 0⟩, ⟨42929202235980580000000, 0⟩)

def priceD6Chunk056_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk051 compactSamplesD6Chunk051_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk051 compactSamplesD6Chunk051_checked ⟨1, by decide⟩]

theorem priceD6Chunk056_ledger : (compactLinkedCheck geometryD6Chunk056 priceD6Chunk056_scores priceD6Chunk056 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk056) 146932807680000000000000 608558832000) = true := by decide +kernel

theorem priceD6Chunk056_checked : compactChargeCheck geometryD6Chunk056 priceD6Chunk056 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk056_ledger).1

theorem priceD6Chunk056_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk056) 146932807680000000000000 608558832000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk056_ledger).2

def priceD6Chunk057 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 988713964704741390000000⟩, ⟨0, 988713545274829260000000⟩)
  | .score2 => (⟨0, 884747593578729627972772⟩, ⟨0, 884747235811594555075304⟩)
  | .score3 => (⟨358862943988356720000000, 0⟩, ⟨358863160042529400000000, 0⟩)
  | .score4 => (⟨1033550357688039338663016, 0⟩, ⟨1033550738060684009512740, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨884747235811594555075304, 0⟩, ⟨884747593578729627972772, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨42546498159866440, 0⟩, ⟨42546540520512020, 0⟩)
  | .rough => (⟨154148966339171600000000, 0⟩, ⟨154149025653995560000000, 0⟩)

def priceD6Chunk057_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk052 compactSamplesD6Chunk052_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk052 compactSamplesD6Chunk052_checked ⟨1, by decide⟩]

theorem priceD6Chunk057_ledger : (compactLinkedCheck geometryD6Chunk057 priceD6Chunk057_scores priceD6Chunk057 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk057) 146932807680000000000000 2180169165000) = true := by decide +kernel

theorem priceD6Chunk057_checked : compactChargeCheck geometryD6Chunk057 priceD6Chunk057 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk057_ledger).1

theorem priceD6Chunk057_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk057) 146932807680000000000000 2180169165000 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk057_ledger).2

def priceD6Chunk058 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1409143733423312160000000⟩, ⟨0, 1409143116786839880000000⟩)
  | .score2 => (⟨0, 1301589953716760182806544⟩, ⟨0, 1301589386342254026351824⟩)
  | .score3 => (⟨330872120948263950000000, 0⟩, ⟨330872250908423520000000, 0⟩)
  | .score4 => (⟨1621076822006986812587372, 0⟩, ⟨1621077533581764727368928, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1301589386342254026351824, 0⟩, ⟨1301589953716760182806544, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨234857186131139980000000, 0⟩, ⟨234857288903885360000000, 0⟩)

def priceD6Chunk058_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk053 compactSamplesD6Chunk053_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk053 compactSamplesD6Chunk053_checked ⟨1, by decide⟩]

theorem priceD6Chunk058_ledger : (compactLinkedCheck geometryD6Chunk058 priceD6Chunk058_scores priceD6Chunk058 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk058) 146932807680000000000000 3285599399700) = true := by decide +kernel

theorem priceD6Chunk058_checked : compactChargeCheck geometryD6Chunk058 priceD6Chunk058 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk058_ledger).1

theorem priceD6Chunk058_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk058) 146932807680000000000000 3285599399700 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk058_ledger).2

end Goldbach.DS6.Finite
