import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD5Chunk053 : List (CompactSampleData 5) := [
  ⟨⟨![6253, 6476, 7171, 11377, 11923], 12⟩, ⟨⟨2320000000, 2260000000⟩, ⟨2406666666, 2386666662⟩, ⟨2240000000, 2240000000⟩, ⟨2246293652, 2220817476⟩⟩⟩,
  ⟨⟨![5943, 6342, 7717, 11474, 11724], 12⟩, ⟨⟨2300000000, 2280000000⟩, ⟨2404444444, 2386666662⟩, ⟨2240000000, 2240000000⟩, ⟨2246666668, 2236373032⟩⟩⟩,
  ⟨⟨![4968, 5052, 5288, 8449, 8643], 9⟩, ⟨⟨2340000000, 2240000000⟩, ⟨2408888888, 2386666662⟩, ⟨2240000000, 2240000000⟩, ⟨2245920636, 2205261920⟩⟩⟩]

theorem compactSamplesD5Chunk053_component0_pos : compactSamplesD5Chunk053.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk053_component0_neg : compactSamplesD5Chunk053.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk053_component0 : compactSamplesD5Chunk053.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk053_component0_pos compactSamplesD5Chunk053_component0_neg

theorem compactSamplesD5Chunk053_component1_pos : compactSamplesD5Chunk053.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk053_component1_neg : compactSamplesD5Chunk053.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk053_component1 : compactSamplesD5Chunk053.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk053_component1_pos compactSamplesD5Chunk053_component1_neg

theorem compactSamplesD5Chunk053_component2_pos : compactSamplesD5Chunk053.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk053_component2_neg : compactSamplesD5Chunk053.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk053_component2 : compactSamplesD5Chunk053.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk053_component2_pos compactSamplesD5Chunk053_component2_neg

theorem compactSamplesD5Chunk053_component3_pos : compactSamplesD5Chunk053.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk053_component3_neg : compactSamplesD5Chunk053.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk053_component3 : compactSamplesD5Chunk053.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk053_component3_pos compactSamplesD5Chunk053_component3_neg

theorem compactSamplesD5Chunk053_checked : compactSamplesD5Chunk053.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk053_component0 compactSamplesD5Chunk053_component1 compactSamplesD5Chunk053_component2 compactSamplesD5Chunk053_component3

def compactSamplesD5Chunk054 : List (CompactSampleData 5) := [
  ⟨⟨![2357, 2431, 2904, 4714, 5594], 5⟩, ⟨⟨2260000000, 2300000000⟩, ⟨2382222220, 2382222216⟩, ⟨2240000000, 2240000000⟩, ⟨2247404762, 2218738106⟩⟩⟩,
  ⟨⟨![6792, 8220, 10947, 11939, 12502], 14⟩, ⟨⟨1210000000, 1210000000⟩, ⟨1273333334, 1246666664⟩, ⟨1120000000, 1120000000⟩, ⟨1133333332, 1120000000⟩⟩⟩,
  ⟨⟨![4398, 5316, 6318, 8100, 8268], 9⟩, ⟨⟨1250000000, 1230000000⟩, ⟨1275555556, 1248888886⟩, ⟨1126666666, 1120000000⟩, ⟨1133333332, 1113777778⟩⟩⟩]

theorem compactSamplesD5Chunk054_component0_pos : compactSamplesD5Chunk054.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk054_component0_neg : compactSamplesD5Chunk054.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk054_component0 : compactSamplesD5Chunk054.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk054_component0_pos compactSamplesD5Chunk054_component0_neg

theorem compactSamplesD5Chunk054_component1_pos : compactSamplesD5Chunk054.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk054_component1_neg : compactSamplesD5Chunk054.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk054_component1 : compactSamplesD5Chunk054.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk054_component1_pos compactSamplesD5Chunk054_component1_neg

theorem compactSamplesD5Chunk054_component2_pos : compactSamplesD5Chunk054.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk054_component2_neg : compactSamplesD5Chunk054.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk054_component2 : compactSamplesD5Chunk054.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk054_component2_pos compactSamplesD5Chunk054_component2_neg

theorem compactSamplesD5Chunk054_component3_pos : compactSamplesD5Chunk054.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk054_component3_neg : compactSamplesD5Chunk054.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk054_component3 : compactSamplesD5Chunk054.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk054_component3_pos compactSamplesD5Chunk054_component3_neg

theorem compactSamplesD5Chunk054_checked : compactSamplesD5Chunk054.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk054_component0 compactSamplesD5Chunk054_component1 compactSamplesD5Chunk054_component2 compactSamplesD5Chunk054_component3

def compactSamplesD5Chunk055 : List (CompactSampleData 5) := [
  ⟨⟨![3294, 4449, 4551, 4602, 4704], 6⟩, ⟨⟨1270000000, 1150000000⟩, ⟨1286666672, 1233333332⟩, ⟨1120000000, 1120000000⟩, ⟨1120000000, 1093333336⟩⟩⟩,
  ⟨⟨![5976, 7274, 7524, 9227, 9599], 11⟩, ⟨⟨1250000000, 1170000000⟩, ⟨1282222226, 1237777776⟩, ⟨1120000000, 1120000000⟩, ⟨1124444444, 1102222224⟩⟩⟩,
  ⟨⟨![5948, 6629, 6971, 9928, 10124], 11⟩, ⟨⟨1290000000, 1190000000⟩, ⟨1284444448, 1239999998⟩, ⟨1126666666, 1120000000⟩, ⟨1124444444, 1096000002⟩⟩⟩]

theorem compactSamplesD5Chunk055_component0_pos : compactSamplesD5Chunk055.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk055_component0_neg : compactSamplesD5Chunk055.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk055_component0 : compactSamplesD5Chunk055.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk055_component0_pos compactSamplesD5Chunk055_component0_neg

theorem compactSamplesD5Chunk055_component1_pos : compactSamplesD5Chunk055.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk055_component1_neg : compactSamplesD5Chunk055.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk055_component1 : compactSamplesD5Chunk055.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk055_component1_pos compactSamplesD5Chunk055_component1_neg

theorem compactSamplesD5Chunk055_component2_pos : compactSamplesD5Chunk055.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk055_component2_neg : compactSamplesD5Chunk055.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk055_component2 : compactSamplesD5Chunk055.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk055_component2_pos compactSamplesD5Chunk055_component2_neg

theorem compactSamplesD5Chunk055_component3_pos : compactSamplesD5Chunk055.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk055_component3_neg : compactSamplesD5Chunk055.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk055_component3 : compactSamplesD5Chunk055.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk055_component3_pos compactSamplesD5Chunk055_component3_neg

theorem compactSamplesD5Chunk055_checked : compactSamplesD5Chunk055.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk055_component0 compactSamplesD5Chunk055_component1 compactSamplesD5Chunk055_component2 compactSamplesD5Chunk055_component3

def compactSamplesD5Chunk056 : List (CompactSampleData 5) := [
  ⟨⟨![8546, 10057, 11472, 13142, 14383], 16⟩, ⟨⟨1230000000, 1190000000⟩, ⟨1277777780, 1242222220⟩, ⟨1120000000, 1120000000⟩, ⟨1128888888, 1111111112⟩⟩⟩,
  ⟨⟨![5252, 6012, 6596, 8916, 9224], 10⟩, ⟨⟨1270000000, 1210000000⟩, ⟨1280000002, 1244444442⟩, ⟨1126666666, 1120000000⟩, ⟨1128888888, 1104888890⟩⟩⟩,
  ⟨⟨![8332, 9788, 12172, 13396, 13912], 16⟩, ⟨⟨1210000000, 1210000000⟩, ⟨1273333334, 1246666664⟩, ⟨1120000000, 1120000000⟩, ⟨1133333332, 1120000000⟩⟩⟩]

theorem compactSamplesD5Chunk056_component0_pos : compactSamplesD5Chunk056.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk056_component0_neg : compactSamplesD5Chunk056.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk056_component0 : compactSamplesD5Chunk056.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk056_component0_pos compactSamplesD5Chunk056_component0_neg

theorem compactSamplesD5Chunk056_component1_pos : compactSamplesD5Chunk056.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk056_component1_neg : compactSamplesD5Chunk056.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk056_component1 : compactSamplesD5Chunk056.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk056_component1_pos compactSamplesD5Chunk056_component1_neg

theorem compactSamplesD5Chunk056_component2_pos : compactSamplesD5Chunk056.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk056_component2_neg : compactSamplesD5Chunk056.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk056_component2 : compactSamplesD5Chunk056.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk056_component2_pos compactSamplesD5Chunk056_component2_neg

theorem compactSamplesD5Chunk056_component3_pos : compactSamplesD5Chunk056.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk056_component3_neg : compactSamplesD5Chunk056.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk056_component3 : compactSamplesD5Chunk056.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk056_component3_pos compactSamplesD5Chunk056_component3_neg

theorem compactSamplesD5Chunk056_checked : compactSamplesD5Chunk056.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk056_component0 compactSamplesD5Chunk056_component1 compactSamplesD5Chunk056_component2 compactSamplesD5Chunk056_component3

end Goldbach.DS6.Finite
