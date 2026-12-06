import Goldbach.DoubleSieve6Data225GeometryD6Part51B
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part109
import Goldbach.DoubleSieve6Data225SamplesD6Part110

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk252 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3787091987648658660000000⟩, ⟨0, 3787091024986934640000000⟩)
  | .score2 => (⟨0, 1496134535830059602547708⟩, ⟨0, 1496134155519400044930832⟩)
  | .score3 => (⟨1262363590838066546957008, 0⟩, ⟨1262363911725286494474252, 0⟩)
  | .score4 => (⟨1528862406551282966697192, 0⟩, ⟨1528862795181318624501798, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1496134155519400044930832, 0⟩, ⟨1496134535830059602547708, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨420787891665214960000000, 0⟩, ⟨420787998627628740000000, 0⟩)

def priceD6Chunk252_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk217 compactSamplesD6Chunk217_checked ⟨0, by decide⟩]

theorem priceD6Chunk252_ledger : (compactLinkedCheck geometryD6Chunk252 priceD6Chunk252_scores priceD6Chunk252 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk252) 146932807680000000000000 6260742622800) = true := by decide +kernel

theorem priceD6Chunk252_checked : compactChargeCheck geometryD6Chunk252 priceD6Chunk252 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk252_ledger).1

theorem priceD6Chunk252_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk252) 146932807680000000000000 6260742622800 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk252_ledger).2

def priceD6Chunk253 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2270713599536403420000000⟩, ⟨0, 2270713455464219820000000⟩)
  | .score2 => (⟨0, 841004700463319853866160⟩, ⟨0, 841004647103273197893360⟩)
  | .score3 => (⟨504602939642860949684004, 0⟩, ⟨504602971658898548079924, 0⟩)
  | .score4 => (⟨946631046458859733890330, 0⟩, ⟨946631106520688142353730, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨841004647103273197893360, 0⟩, ⟨841004700463319853866160, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨252301495051579980000000, 0⟩, ⟨252301511059600380000000, 0⟩)

def priceD6Chunk253_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk217 compactSamplesD6Chunk217_checked ⟨1, by decide⟩]

theorem priceD6Chunk253_ledger : (compactLinkedCheck geometryD6Chunk253 priceD6Chunk253_scores priceD6Chunk253 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk253) 146932807680000000000000 3689548825500) = true := by decide +kernel

theorem priceD6Chunk253_checked : compactChargeCheck geometryD6Chunk253 priceD6Chunk253 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk253_ledger).1

theorem priceD6Chunk253_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk253) 146932807680000000000000 3689548825500 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk253_ledger).2

def priceD6Chunk254 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 5301694119625897500000000⟩, ⟨0, 5301693538601402880000000⟩)
  | .score2 => (⟨0, 1963589629240092462830000⟩, ⟨0, 1963589414045921273866240⟩)
  | .score3 => (⟨1178154001873788671079936, 0⟩, ⟨1178154130990330119424500, 0⟩)
  | .score4 => (⟨2210207408765452964734720, 0⟩, ⟨2210207650987043732521250, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1963589414045921273866240, 0⟩, ⟨1963589629240092462830000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨589077059844600320000000, 0⟩, ⟨589077124402877500000000, 0⟩)

def priceD6Chunk254_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk218 compactSamplesD6Chunk218_checked ⟨0, by decide⟩]

theorem priceD6Chunk254_ledger : (compactLinkedCheck geometryD6Chunk254 priceD6Chunk254_scores priceD6Chunk254 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk254) 146932807680000000000000 8601304885200) = true := by decide +kernel

theorem priceD6Chunk254_checked : compactChargeCheck geometryD6Chunk254 priceD6Chunk254 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk254_ledger).1

theorem priceD6Chunk254_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk254) 146932807680000000000000 8601304885200 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk254_ledger).2

def priceD6Chunk255 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3194682642986329260000000⟩, ⟨0, 3194682111414054720000000⟩)
  | .score2 => (⟨0, 1183215320412322987210480⟩, ⟨0, 1183215123533781538658560⟩)
  | .score3 => (⟨709929287099076350798784, 0⟩, ⟨709929405226236658081572, 0⟩)
  | .score4 => (⟨1331711198548776445552504, 0⟩, ⟨1331711420107237908073222, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1183215123533781538658560, 0⟩, ⟨1183215320412322987210480, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨354964679046006080000000, 0⟩, ⟨354964738109592140000000, 0⟩)

def priceD6Chunk255_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk218 compactSamplesD6Chunk218_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk219 compactSamplesD6Chunk219_checked ⟨0, by decide⟩]

theorem priceD6Chunk255_ledger : (compactLinkedCheck geometryD6Chunk255 priceD6Chunk255_scores priceD6Chunk255 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk255) 146932807680000000000000 5149928998350) = true := by decide +kernel

theorem priceD6Chunk255_checked : compactChargeCheck geometryD6Chunk255 priceD6Chunk255 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk255_ledger).1

theorem priceD6Chunk255_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk255) 146932807680000000000000 5149928998350 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk255_ledger).2

end Goldbach.DS6.Finite
