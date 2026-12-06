import Goldbach.DoubleSieve6Data225GeometryD7Part02
import Goldbach.DoubleSieve6Data225SampleChecks
import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve6Data225SamplesD7Part06
import Goldbach.DoubleSieve6Data225SamplesD7Part07

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def priceD7Chunk006 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 468012871498680000000⟩, ⟨0, 468012854663040000000⟩)
  | .score2 => (⟨0, 1681379181039967903890⟩, ⟨0, 1681379120556386533920⟩)
  | .score3 => (⟨819022495660320000000, 0⟩, ⟨819022525122690000000, 0⟩)
  | .score4 => (⟨4004109196162290813472, 0⟩, ⟨4004109340200515993874, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1681379120556386533920, 0⟩, ⟨1681379181039967903890, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨78002142443840000000, 0⟩, ⟨78002145249780000000, 0⟩)

def priceD7Chunk006_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk011 compactSamplesD7Chunk011_checked ⟨0, by decide⟩]

theorem priceD7Chunk006_ledger : (compactLinkedCheck geometryD7Chunk006 priceD7Chunk006_scores priceD7Chunk006 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk006) 9330821018910720000000000000000 4388618620108800) = true := by decide +kernel

theorem priceD7Chunk006_checked : compactChargeCheck geometryD7Chunk006 priceD7Chunk006 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk006_ledger).1

theorem priceD7Chunk006_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk006) 9330821018910720000000000000000 4388618620108800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk006_ledger).2

def priceD7Chunk007 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 344723781965280000000⟩, ⟨0, 344723720232800000000⟩)
  | .score2 => (⟨0, 1015019806829267785830⟩, ⟨0, 1015019625061449019550⟩)
  | .score3 => (⟨387814185261900000000, 0⟩, ⟨387814254710940000000, 0⟩)
  | .score4 => (⟨2202401114548344542010, 0⟩, ⟨2202401508950222846226, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1015019625061449019550, 0⟩, ⟨1015019806829267785830, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨43090465029100000000, 0⟩, ⟨43090472745660000000, 0⟩)

def priceD7Chunk007_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk012 compactSamplesD7Chunk012_checked ⟨0, by decide⟩]

theorem priceD7Chunk007_ledger : (compactLinkedCheck geometryD7Chunk007 priceD7Chunk007_scores priceD7Chunk007 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk007) 9330821018910720000000000000000 2429416945342800) = true := by decide +kernel

theorem priceD7Chunk007_checked : compactChargeCheck geometryD7Chunk007 priceD7Chunk007 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk007_ledger).1

theorem priceD7Chunk007_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk007) 9330821018910720000000000000000 2429416945342800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk007_ledger).2

def priceD7Chunk008 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 518276899867080000000⟩, ⟨0, 518276795738400000000⟩)
  | .score2 => (⟨0, 1861957314678047704590⟩, ⟨0, 1861956940586210998200⟩)
  | .score3 => (⟨906984392542200000000, 0⟩, ⟨906984574767390000000, 0⟩)
  | .score4 => (⟨4434145052421224904120, 0⟩, ⟨4434145943299757444494, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1861956940586210998200, 0⟩, ⟨1861957314678047704590, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨86379465956400000000, 0⟩, ⟨86379483311180000000, 0⟩)

def priceD7Chunk008_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk013 compactSamplesD7Chunk013_checked ⟨0, by decide⟩]

theorem priceD7Chunk008_ledger : (compactLinkedCheck geometryD7Chunk008 priceD7Chunk008_scores priceD7Chunk008 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk008) 9330821018910720000000000000000 4858833890685600) = true := by decide +kernel

theorem priceD7Chunk008_checked : compactChargeCheck geometryD7Chunk008 priceD7Chunk008 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk008_ledger).1

theorem priceD7Chunk008_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk008) 9330821018910720000000000000000 4858833890685600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk008_ledger).2

def priceD7Chunk009 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 519078722809760000000⟩, ⟨0, 519078660692240000000⟩)
  | .score2 => (⟨0, 2537717544345440893220⟩, ⟨0, 2537717240659866069530⟩)
  | .score3 => (⟨1557235982076720000000, 0⟩, ⟨1557236168429280000000, 0⟩)
  | .score4 => (⟨6690345877349460204230, 0⟩, ⟨6690346677975117381020, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2537717240659866069530, 0⟩, ⟨2537717544345440893220, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨129769665173060000000, 0⟩, ⟨129769680702440000000, 0⟩)

def priceD7Chunk009_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk014 compactSamplesD7Chunk014_checked ⟨0, by decide⟩]

theorem priceD7Chunk009_ledger : (compactLinkedCheck geometryD7Chunk009 priceD7Chunk009_scores priceD7Chunk009 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk009) 9330821018910720000000000000000 7288250836028400) = true := by decide +kernel

theorem priceD7Chunk009_checked : compactChargeCheck geometryD7Chunk009 priceD7Chunk009 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk009_ledger).1

theorem priceD7Chunk009_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk009) 9330821018910720000000000000000 7288250836028400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk009_ledger).2

end Goldbach.DS6.Finite
