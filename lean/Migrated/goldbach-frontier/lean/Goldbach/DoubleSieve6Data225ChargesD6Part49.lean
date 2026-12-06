import Goldbach.DoubleSieve6Data225GeometryD6Part49
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD6Part104
import Goldbach.DoubleSieve6Data225SamplesD6Part105
import Goldbach.DoubleSieve6Data225SamplesD6Part106

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD6Chunk241 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2817450652690911360000000⟩, ⟨0, 2817449547131109600000000⟩)
  | .score2 => (⟨0, 1252199812683488898484464⟩, ⟨0, 1252199321323764336117540⟩)
  | .score3 => (⟨1408724703129316121722260, 0⟩, ⟨1408725255909189362727216, 0⟩)
  | .score4 => (⟨1408724527038719426027910, 0⟩, ⟨1408725079818523569545256, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1252199321323764336117540, 0⟩, ⟨1252199812683488898484464, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨352181193391388700000000, 0⟩, ⟨352181331586363920000000, 0⟩)

def priceD6Chunk241_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk208 compactSamplesD6Chunk208_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk209 compactSamplesD6Chunk209_checked ⟨0, by decide⟩]

theorem priceD6Chunk241_ledger : (compactLinkedCheck geometryD6Chunk241 priceD6Chunk241_scores priceD6Chunk241 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk241) 146932807680000000000000 5169125226150) = true := by decide +kernel

theorem priceD6Chunk241_checked : compactChargeCheck geometryD6Chunk241 priceD6Chunk241 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk241_ledger).1

theorem priceD6Chunk241_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk241) 146932807680000000000000 5169125226150 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk241_ledger).2

def priceD6Chunk242 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1307606212117540390000000⟩, ⟨0, 1307606009952822160000000⟩)
  | .score2 => (⟨0, 569760857912029048566836⟩, ⟨0, 569760768765626081389808⟩)
  | .score3 => (⟨608926343823968059628304, 0⟩, ⟨608926442132161135325784, 0⟩)
  | .score4 => (⟨591090339466183487019208, 0⟩, ⟨591090431110752709388116, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨569760768765626081389808, 0⟩, ⟨569760857912029048566836, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨161848014501858480000000, 0⟩, ⟨161848039673371080000000, 0⟩)

def priceD6Chunk242_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk209 compactSamplesD6Chunk209_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk210 compactSamplesD6Chunk210_checked ⟨0, by decide⟩]

theorem priceD6Chunk242_ledger : (compactLinkedCheck geometryD6Chunk242 priceD6Chunk242_scores priceD6Chunk242 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk242) 146932807680000000000000 2357973890100) = true := by decide +kernel

theorem priceD6Chunk242_checked : compactChargeCheck geometryD6Chunk242 priceD6Chunk242 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk242_ledger).1

theorem priceD6Chunk242_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk242) 146932807680000000000000 2357973890100 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk242_ledger).2

def priceD6Chunk243 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2728164947449495640000000⟩, ⟨0, 2728164426275173110000000⟩)
  | .score2 => (⟨0, 1069868178895496729490880⟩, ⟨0, 1069867974513491215659120⟩)
  | .score3 => (⟨802401237653535002348868, 0⟩, ⟨802401390940088189423632, 0⟩)
  | .score4 => (⟨1204238577961343055101610, 0⟩, ⟨1204238808012808791129640, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1069867974513491215659120, 0⟩, ⟨1069868178895496729490880, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨320960520738255660000000, 0⟩, ⟨320960582052881840000000, 0⟩)

def priceD6Chunk243_scores : List (CompactVerifiedSample 6) := [
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk210 compactSamplesD6Chunk210_checked ⟨1, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD6Chunk211 compactSamplesD6Chunk211_checked ⟨0, by decide⟩]

theorem priceD6Chunk243_ledger : (compactLinkedCheck geometryD6Chunk243 priceD6Chunk243_scores priceD6Chunk243 &&
    volumeSumCheck (packetsToGeometry geometryD6Chunk243) 146932807680000000000000 4679441639100) = true := by decide +kernel

theorem priceD6Chunk243_checked : compactChargeCheck geometryD6Chunk243 priceD6Chunk243 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD6Chunk243_ledger).1

theorem priceD6Chunk243_volume : volumeSumCheck (packetsToGeometry geometryD6Chunk243) 146932807680000000000000 4679441639100 = true :=
  (Bool.and_eq_true_iff.mp priceD6Chunk243_ledger).2

end Goldbach.DS6.Finite
