import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD5Chunk057 : List (CompactSampleData 5) := [
  ⟨⟨![4036, 4852, 5400, 7200, 7312], 8⟩, ⟨⟨1250000000, 1230000000⟩, ⟨1275555556, 1248888886⟩, ⟨1126666666, 1120000000⟩, ⟨1133333332, 1113777778⟩⟩⟩,
  ⟨⟨![5568, 7491, 7784, 8814, 9943], 11⟩, ⟨⟨1210000000, 1210000000⟩, ⟨1273333334, 1246666664⟩, ⟨1120000000, 1120000000⟩, ⟨1133333332, 1120000000⟩⟩⟩,
  ⟨⟨![2376, 3256, 3312, 4444, 4612], 5⟩, ⟨⟨1250000000, 1230000000⟩, ⟨1275555556, 1248888886⟩, ⟨1126666666, 1120000000⟩, ⟨1133333332, 1113777778⟩⟩⟩]

theorem compactSamplesD5Chunk057_component0_pos : compactSamplesD5Chunk057.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk057_component0_neg : compactSamplesD5Chunk057.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk057_component0 : compactSamplesD5Chunk057.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk057_component0_pos compactSamplesD5Chunk057_component0_neg

theorem compactSamplesD5Chunk057_component1_pos : compactSamplesD5Chunk057.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk057_component1_neg : compactSamplesD5Chunk057.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk057_component1 : compactSamplesD5Chunk057.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk057_component1_pos compactSamplesD5Chunk057_component1_neg

theorem compactSamplesD5Chunk057_component2_pos : compactSamplesD5Chunk057.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk057_component2_neg : compactSamplesD5Chunk057.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk057_component2 : compactSamplesD5Chunk057.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk057_component2_pos compactSamplesD5Chunk057_component2_neg

theorem compactSamplesD5Chunk057_component3_pos : compactSamplesD5Chunk057.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk057_component3_neg : compactSamplesD5Chunk057.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk057_component3 : compactSamplesD5Chunk057.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk057_component3_pos compactSamplesD5Chunk057_component3_neg

theorem compactSamplesD5Chunk057_checked : compactSamplesD5Chunk057.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk057_component0 compactSamplesD5Chunk057_component1 compactSamplesD5Chunk057_component2 compactSamplesD5Chunk057_component3

def compactSamplesD5Chunk058 : List (CompactSampleData 5) := [
  ⟨⟨![3860, 4676, 4824, 7090, 8350], 8⟩, ⟨⟨1250000000, 1230000000⟩, ⟨1266666668, 1244444442⟩, ⟨1126666666, 1120000000⟩, ⟨1124444446, 1118222224⟩⟩⟩,
  ⟨⟨![2468, 2904, 2978, 4204, 5446], 5⟩, ⟨⟨1240000000, 1260000000⟩, ⟨1262222224, 1248888886⟩, ⟨1126666666, 1120000000⟩, ⟨1124444446, 1113777778⟩⟩⟩,
  ⟨⟨![4008, 4676, 5957, 6439, 7720], 8⟩, ⟨⟨1230000000, 1190000000⟩, ⟨1264444446, 1237777776⟩, ⟨1120000000, 1120000000⟩, ⟨1125182542, 1113333336⟩⟩⟩]

theorem compactSamplesD5Chunk058_component0_pos : compactSamplesD5Chunk058.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk058_component0_neg : compactSamplesD5Chunk058.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk058_component0 : compactSamplesD5Chunk058.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk058_component0_pos compactSamplesD5Chunk058_component0_neg

theorem compactSamplesD5Chunk058_component1_pos : compactSamplesD5Chunk058.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk058_component1_neg : compactSamplesD5Chunk058.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk058_component1 : compactSamplesD5Chunk058.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk058_component1_pos compactSamplesD5Chunk058_component1_neg

theorem compactSamplesD5Chunk058_component2_pos : compactSamplesD5Chunk058.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk058_component2_neg : compactSamplesD5Chunk058.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk058_component2 : compactSamplesD5Chunk058.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk058_component2_pos compactSamplesD5Chunk058_component2_neg

theorem compactSamplesD5Chunk058_component3_pos : compactSamplesD5Chunk058.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk058_component3_neg : compactSamplesD5Chunk058.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk058_component3 : compactSamplesD5Chunk058.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk058_component3_pos compactSamplesD5Chunk058_component3_neg

theorem compactSamplesD5Chunk058_checked : compactSamplesD5Chunk058.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk058_component0 compactSamplesD5Chunk058_component1 compactSamplesD5Chunk058_component2 compactSamplesD5Chunk058_component3

def compactSamplesD5Chunk059 : List (CompactSampleData 5) := [
  ⟨⟨![4008, 4676, 5344, 7052, 7720], 8⟩, ⟨⟨1270000000, 1210000000⟩, ⟨1268888890, 1239999998⟩, ⟨1126666666, 1120000000⟩, ⟨1124071430, 1109333336⟩⟩⟩,
  ⟨⟨![3860, 4676, 6105, 6587, 7572], 8⟩, ⟨⟨1210000000, 1210000000⟩, ⟨1260000000, 1237777776⟩, ⟨1120000000, 1120000000⟩, ⟨1129626986, 1113333336⟩⟩⟩,
  ⟨⟨![3860, 4676, 5566, 7126, 7572], 8⟩, ⟨⟨1250000000, 1230000000⟩, ⟨1264444444, 1239999998⟩, ⟨1126666666, 1120000000⟩, ⟨1128515874, 1109333336⟩⟩⟩]

theorem compactSamplesD5Chunk059_component0_pos : compactSamplesD5Chunk059.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk059_component0_neg : compactSamplesD5Chunk059.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk059_component0 : compactSamplesD5Chunk059.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk059_component0_pos compactSamplesD5Chunk059_component0_neg

theorem compactSamplesD5Chunk059_component1_pos : compactSamplesD5Chunk059.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk059_component1_neg : compactSamplesD5Chunk059.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk059_component1 : compactSamplesD5Chunk059.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk059_component1_pos compactSamplesD5Chunk059_component1_neg

theorem compactSamplesD5Chunk059_component2_pos : compactSamplesD5Chunk059.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk059_component2_neg : compactSamplesD5Chunk059.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk059_component2 : compactSamplesD5Chunk059.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk059_component2_pos compactSamplesD5Chunk059_component2_neg

theorem compactSamplesD5Chunk059_component3_pos : compactSamplesD5Chunk059.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk059_component3_neg : compactSamplesD5Chunk059.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk059_component3 : compactSamplesD5Chunk059.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk059_component3_pos compactSamplesD5Chunk059_component3_neg

theorem compactSamplesD5Chunk059_checked : compactSamplesD5Chunk059.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk059_component0 compactSamplesD5Chunk059_component1 compactSamplesD5Chunk059_component2 compactSamplesD5Chunk059_component3

def compactSamplesD5Chunk060 : List (CompactSampleData 5) := [
  ⟨⟨![5437, 6448, 8105, 8485, 11125], 11⟩, ⟨⟨1210000000, 1210000000⟩, ⟨1262222224, 1242222220⟩, ⟨1120000000, 1120000000⟩, ⟨1125555558, 1122222224⟩⟩⟩,
  ⟨⟨![6829, 8220, 9445, 11469, 14437], 14⟩, ⟨⟨1250000000, 1230000000⟩, ⟨1266666668, 1244444442⟩, ⟨1126666666, 1120000000⟩, ⟨1124444446, 1118222224⟩⟩⟩,
  ⟨⟨![2357, 2904, 3628, 3702, 5409], 5⟩, ⟨⟨1290000000, 1250000000⟩, ⟨1271111112, 1246666664⟩, ⟨1133333332, 1120000000⟩, ⟨1123333334, 1114222224⟩⟩⟩]

theorem compactSamplesD5Chunk060_component0_pos : compactSamplesD5Chunk060.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk060_component0_neg : compactSamplesD5Chunk060.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk060_component0 : compactSamplesD5Chunk060.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk060_component0_pos compactSamplesD5Chunk060_component0_neg

theorem compactSamplesD5Chunk060_component1_pos : compactSamplesD5Chunk060.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk060_component1_neg : compactSamplesD5Chunk060.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk060_component1 : compactSamplesD5Chunk060.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk060_component1_pos compactSamplesD5Chunk060_component1_neg

theorem compactSamplesD5Chunk060_component2_pos : compactSamplesD5Chunk060.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk060_component2_neg : compactSamplesD5Chunk060.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk060_component2 : compactSamplesD5Chunk060.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk060_component2_pos compactSamplesD5Chunk060_component2_neg

theorem compactSamplesD5Chunk060_component3_pos : compactSamplesD5Chunk060.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk060_component3_neg : compactSamplesD5Chunk060.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk060_component3 : compactSamplesD5Chunk060.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk060_component3_pos compactSamplesD5Chunk060_component3_neg

theorem compactSamplesD5Chunk060_checked : compactSamplesD5Chunk060.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk060_component0 compactSamplesD5Chunk060_component1 compactSamplesD5Chunk060_component2 compactSamplesD5Chunk060_component3

end Goldbach.DS6.Finite
