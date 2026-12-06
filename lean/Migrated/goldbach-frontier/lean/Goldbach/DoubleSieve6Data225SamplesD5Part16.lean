import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD5Chunk061 : List (CompactSampleData 5) := [
  ⟨⟨![2579, 2904, 3554, 3628, 5335], 5⟩, ⟨⟨1200000000, 1240000000⟩, ⟨1257777780, 1246666664⟩, ⟨1120000000, 1120000000⟩, ⟨1125555558, 1117777778⟩⟩⟩,
  ⟨⟨![4509, 5242, 5929, 6969, 9751], 9⟩, ⟨⟨1240000000, 1260000000⟩, ⟨1262222224, 1248888886⟩, ⟨1126666666, 1120000000⟩, ⟨1124444446, 1113777778⟩⟩⟩,
  ⟨⟨![2431, 2904, 3554, 3628, 5483], 5⟩, ⟨⟨1280000000, 1280000000⟩, ⟨1266666668, 1251111108⟩, ⟨1133333332, 1120000000⟩, ⟨1123333334, 1109777778⟩⟩⟩]

theorem compactSamplesD5Chunk061_component0_pos : compactSamplesD5Chunk061.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk061_component0_neg : compactSamplesD5Chunk061.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk061_component0 : compactSamplesD5Chunk061.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk061_component0_pos compactSamplesD5Chunk061_component0_neg

theorem compactSamplesD5Chunk061_component1_pos : compactSamplesD5Chunk061.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk061_component1_neg : compactSamplesD5Chunk061.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk061_component1 : compactSamplesD5Chunk061.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk061_component1_pos compactSamplesD5Chunk061_component1_neg

theorem compactSamplesD5Chunk061_component2_pos : compactSamplesD5Chunk061.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk061_component2_neg : compactSamplesD5Chunk061.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk061_component2 : compactSamplesD5Chunk061.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk061_component2_pos compactSamplesD5Chunk061_component2_neg

theorem compactSamplesD5Chunk061_component3_pos : compactSamplesD5Chunk061.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk061_component3_neg : compactSamplesD5Chunk061.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk061_component3 : compactSamplesD5Chunk061.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk061_component3_pos compactSamplesD5Chunk061_component3_neg

theorem compactSamplesD5Chunk061_checked : compactSamplesD5Chunk061.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk061_component0 compactSamplesD5Chunk061_component1 compactSamplesD5Chunk061_component2 compactSamplesD5Chunk061_component3

def compactSamplesD5Chunk062 : List (CompactSampleData 5) := [
  ⟨⟨![2784, 3108, 3154, 4291, 4663], 5⟩, ⟨⟨1250000000, 1170000000⟩, ⟨1266666668, 1233333332⟩, ⟨1120000000, 1120000000⟩, ⟨1124809526, 1104444448⟩⟩⟩,
  ⟨⟨![6588, 7093, 7333, 10833, 11353], 12⟩, ⟨⟨1290000000, 1190000000⟩, ⟨1271111112, 1235555554⟩, ⟨1126666666, 1120000000⟩, ⟨1123698414, 1100444448⟩⟩⟩,
  ⟨⟨![8128, 8939, 10512, 12182, 14239], 15⟩, ⟨⟨1230000000, 1190000000⟩, ⟨1264444446, 1237777776⟩, ⟨1120000000, 1120000000⟩, ⟨1125182542, 1113333336⟩⟩⟩]

theorem compactSamplesD5Chunk062_component0_pos : compactSamplesD5Chunk062.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk062_component0_neg : compactSamplesD5Chunk062.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk062_component0 : compactSamplesD5Chunk062.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk062_component0_pos compactSamplesD5Chunk062_component0_neg

theorem compactSamplesD5Chunk062_component1_pos : compactSamplesD5Chunk062.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk062_component1_neg : compactSamplesD5Chunk062.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk062_component1 : compactSamplesD5Chunk062.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk062_component1_pos compactSamplesD5Chunk062_component1_neg

theorem compactSamplesD5Chunk062_component2_pos : compactSamplesD5Chunk062.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk062_component2_neg : compactSamplesD5Chunk062.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk062_component2 : compactSamplesD5Chunk062.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk062_component2_pos compactSamplesD5Chunk062_component2_neg

theorem compactSamplesD5Chunk062_component3_pos : compactSamplesD5Chunk062.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk062_component3_neg : compactSamplesD5Chunk062.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk062_component3 : compactSamplesD5Chunk062.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk062_component3_pos compactSamplesD5Chunk062_component3_neg

theorem compactSamplesD5Chunk062_checked : compactSamplesD5Chunk062.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk062_component0 compactSamplesD5Chunk062_component1 compactSamplesD5Chunk062_component2 compactSamplesD5Chunk062_component3

def compactSamplesD5Chunk063 : List (CompactSampleData 5) := [
  ⟨⟨![6996, 7659, 8373, 11389, 12383], 13⟩, ⟨⟨1270000000, 1210000000⟩, ⟨1268888890, 1239999998⟩, ⟨1126666666, 1120000000⟩, ⟨1124071430, 1109333336⟩⟩⟩,
  ⟨⟨![12508, 15308, 16534, 18079, 23971], 24⟩, ⟨⟨1210000000, 1210000000⟩, ⟨1262222224, 1242222220⟩, ⟨1120000000, 1120000000⟩, ⟨1125555558, 1122222224⟩⟩⟩,
  ⟨⟨![7720, 9166, 9640, 12429, 15045], 15⟩, ⟨⟨1250000000, 1230000000⟩, ⟨1266666668, 1244444442⟩, ⟨1126666666, 1120000000⟩, ⟨1124444446, 1118222224⟩⟩⟩]

theorem compactSamplesD5Chunk063_component0_pos : compactSamplesD5Chunk063.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk063_component0_neg : compactSamplesD5Chunk063.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk063_component0 : compactSamplesD5Chunk063.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk063_component0_pos compactSamplesD5Chunk063_component0_neg

theorem compactSamplesD5Chunk063_component1_pos : compactSamplesD5Chunk063.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk063_component1_neg : compactSamplesD5Chunk063.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk063_component1 : compactSamplesD5Chunk063.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk063_component1_pos compactSamplesD5Chunk063_component1_neg

theorem compactSamplesD5Chunk063_component2_pos : compactSamplesD5Chunk063.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk063_component2_neg : compactSamplesD5Chunk063.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk063_component2 : compactSamplesD5Chunk063.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk063_component2_pos compactSamplesD5Chunk063_component2_neg

theorem compactSamplesD5Chunk063_component3_pos : compactSamplesD5Chunk063.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk063_component3_neg : compactSamplesD5Chunk063.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk063_component3 : compactSamplesD5Chunk063.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk063_component3_pos compactSamplesD5Chunk063_component3_neg

theorem compactSamplesD5Chunk063_checked : compactSamplesD5Chunk063.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk063_component0 compactSamplesD5Chunk063_component1 compactSamplesD5Chunk063_component2 compactSamplesD5Chunk063_component3

def compactSamplesD5Chunk064 : List (CompactSampleData 5) := [
  ⟨⟨![10726, 12498, 13468, 13988, 21320], 20⟩, ⟨⟨1200000000, 1240000000⟩, ⟨1257777780, 1246666664⟩, ⟨1120000000, 1120000000⟩, ⟨1125555558, 1117777778⟩⟩⟩,
  ⟨⟨![6940, 7710, 8230, 10022, 13898], 13⟩, ⟨⟨1240000000, 1260000000⟩, ⟨1262222224, 1248888886⟩, ⟨1126666666, 1120000000⟩, ⟨1124444446, 1113777778⟩⟩⟩,
  ⟨⟨![3775, 4684, 4888, 4994, 10459], 8⟩, ⟨⟨1310000000, 1290000000⟩, ⟨1253333334, 1248888884⟩, ⟨1139999998, 1120000000⟩, ⟨1124444444, 1114666666⟩⟩⟩]

theorem compactSamplesD5Chunk064_component0_pos : compactSamplesD5Chunk064.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk064_component0_neg : compactSamplesD5Chunk064.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk064_component0 : compactSamplesD5Chunk064.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk064_component0_pos compactSamplesD5Chunk064_component0_neg

theorem compactSamplesD5Chunk064_component1_pos : compactSamplesD5Chunk064.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk064_component1_neg : compactSamplesD5Chunk064.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk064_component1 : compactSamplesD5Chunk064.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk064_component1_pos compactSamplesD5Chunk064_component1_neg

theorem compactSamplesD5Chunk064_component2_pos : compactSamplesD5Chunk064.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk064_component2_neg : compactSamplesD5Chunk064.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk064_component2 : compactSamplesD5Chunk064.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk064_component2_pos compactSamplesD5Chunk064_component2_neg

theorem compactSamplesD5Chunk064_component3_pos : compactSamplesD5Chunk064.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk064_component3_neg : compactSamplesD5Chunk064.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk064_component3 : compactSamplesD5Chunk064.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk064_component3_pos compactSamplesD5Chunk064_component3_neg

theorem compactSamplesD5Chunk064_checked : compactSamplesD5Chunk064.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk064_component0 compactSamplesD5Chunk064_component1 compactSamplesD5Chunk064_component2 compactSamplesD5Chunk064_component3

end Goldbach.DS6.Finite
