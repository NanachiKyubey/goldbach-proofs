import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD5Chunk065 : List (CompactSampleData 5) := [
  ⟨⟨![4313, 5176, 5306, 5486, 12119], 9⟩, ⟨⟨1350000000, 1310000000⟩, ⟨1260000002, 1251111106⟩, ⟨1139999998, 1120000000⟩, ⟨1127777778, 1119111112⟩⟩⟩,
  ⟨⟨![3860, 4676, 4824, 6236, 9204], 8⟩, ⟨⟨1230000000, 1250000000⟩, ⟨1248888890, 1244444440⟩, ⟨1126666666, 1120000000⟩, ⟨1124444444, 1118222222⟩⟩⟩,
  ⟨⟨![2394, 2904, 3052, 3628, 6022], 5⟩, ⟨⟨1270000000, 1270000000⟩, ⟨1251111112, 1246666662⟩, ⟨1133333332, 1120000000⟩, ⟨1124444444, 1116444444⟩⟩⟩]

theorem compactSamplesD5Chunk065_component0_pos : compactSamplesD5Chunk065.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk065_component0_neg : compactSamplesD5Chunk065.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk065_component0 : compactSamplesD5Chunk065.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk065_component0_pos compactSamplesD5Chunk065_component0_neg

theorem compactSamplesD5Chunk065_component1_pos : compactSamplesD5Chunk065.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk065_component1_neg : compactSamplesD5Chunk065.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk065_component1 : compactSamplesD5Chunk065.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk065_component1_pos compactSamplesD5Chunk065_component1_neg

theorem compactSamplesD5Chunk065_component2_pos : compactSamplesD5Chunk065.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk065_component2_neg : compactSamplesD5Chunk065.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk065_component2 : compactSamplesD5Chunk065.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk065_component2_pos compactSamplesD5Chunk065_component2_neg

theorem compactSamplesD5Chunk065_component3_pos : compactSamplesD5Chunk065.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk065_component3_neg : compactSamplesD5Chunk065.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk065_component3 : compactSamplesD5Chunk065.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk065_component3_pos compactSamplesD5Chunk065_component3_neg

theorem compactSamplesD5Chunk065_checked : compactSamplesD5Chunk065.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk065_component0 compactSamplesD5Chunk065_component1 compactSamplesD5Chunk065_component2 compactSamplesD5Chunk065_component3

def compactSamplesD5Chunk066 : List (CompactSampleData 5) := [
  ⟨⟨![5779, 6988, 7215, 7971, 15247], 12⟩, ⟨⟨1310000000, 1290000000⟩, ⟨1253333334, 1248888884⟩, ⟨1139999998, 1120000000⟩, ⟨1124444444, 1114666666⟩⟩⟩,
  ⟨⟨![3923, 4576, 4655, 5039, 10607], 8⟩, ⟨⟨1350000000, 1310000000⟩, ⟨1260000002, 1251111106⟩, ⟨1139999998, 1120000000⟩, ⟨1127777778, 1119111112⟩⟩⟩,
  ⟨⟨![4398, 5316, 5780, 6728, 10178], 9⟩, ⟨⟨1230000000, 1250000000⟩, ⟨1248888890, 1244444440⟩, ⟨1126666666, 1120000000⟩, ⟨1124444444, 1118222222⟩⟩⟩]

theorem compactSamplesD5Chunk066_component0_pos : compactSamplesD5Chunk066.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk066_component0_neg : compactSamplesD5Chunk066.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk066_component0 : compactSamplesD5Chunk066.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk066_component0_pos compactSamplesD5Chunk066_component0_neg

theorem compactSamplesD5Chunk066_component1_pos : compactSamplesD5Chunk066.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk066_component1_neg : compactSamplesD5Chunk066.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk066_component1 : compactSamplesD5Chunk066.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk066_component1_pos compactSamplesD5Chunk066_component1_neg

theorem compactSamplesD5Chunk066_component2_pos : compactSamplesD5Chunk066.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk066_component2_neg : compactSamplesD5Chunk066.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk066_component2 : compactSamplesD5Chunk066.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk066_component2_pos compactSamplesD5Chunk066_component2_neg

theorem compactSamplesD5Chunk066_component3_pos : compactSamplesD5Chunk066.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk066_component3_neg : compactSamplesD5Chunk066.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk066_component3 : compactSamplesD5Chunk066.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk066_component3_pos compactSamplesD5Chunk066_component3_neg

theorem compactSamplesD5Chunk066_checked : compactSamplesD5Chunk066.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk066_component0 compactSamplesD5Chunk066_component1 compactSamplesD5Chunk066_component2 compactSamplesD5Chunk066_component3

def compactSamplesD5Chunk067 : List (CompactSampleData 5) := [
  ⟨⟨![5326, 6448, 7274, 7720, 12832], 11⟩, ⟨⟨1270000000, 1270000000⟩, ⟨1251111112, 1246666662⟩, ⟨1133333332, 1120000000⟩, ⟨1124444444, 1116444444⟩⟩⟩,
  ⟨⟨![5927, 7048, 7493, 7837, 14895], 12⟩, ⟨⟨1310000000, 1290000000⟩, ⟨1253333334, 1248888884⟩, ⟨1139999998, 1120000000⟩, ⟨1124444444, 1114666666⟩⟩⟩,
  ⟨⟨![2605, 2864, 2966, 3068, 6497], 5⟩, ⟨⟨1350000000, 1310000000⟩, ⟨1260000002, 1251111106⟩, ⟨1139999998, 1120000000⟩, ⟨1127777778, 1119111112⟩⟩⟩]

theorem compactSamplesD5Chunk067_component0_pos : compactSamplesD5Chunk067.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk067_component0_neg : compactSamplesD5Chunk067.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk067_component0 : compactSamplesD5Chunk067.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk067_component0_pos compactSamplesD5Chunk067_component0_neg

theorem compactSamplesD5Chunk067_component1_pos : compactSamplesD5Chunk067.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk067_component1_neg : compactSamplesD5Chunk067.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk067_component1 : compactSamplesD5Chunk067.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk067_component1_pos compactSamplesD5Chunk067_component1_neg

theorem compactSamplesD5Chunk067_component2_pos : compactSamplesD5Chunk067.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk067_component2_neg : compactSamplesD5Chunk067.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk067_component2 : compactSamplesD5Chunk067.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk067_component2_pos compactSamplesD5Chunk067_component2_neg

theorem compactSamplesD5Chunk067_component3_pos : compactSamplesD5Chunk067.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk067_component3_neg : compactSamplesD5Chunk067.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk067_component3 : compactSamplesD5Chunk067.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk067_component3_pos compactSamplesD5Chunk067_component3_neg

theorem compactSamplesD5Chunk067_checked : compactSamplesD5Chunk067.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk067_component0 compactSamplesD5Chunk067_component1 compactSamplesD5Chunk067_component2 compactSamplesD5Chunk067_component3

def compactSamplesD5Chunk068 : List (CompactSampleData 5) := [
  ⟨⟨![7850, 9436, 9942, 10077, 16695], 15⟩, ⟨⟨1190000000, 1230000000⟩, ⟨1246666668, 1242222218⟩, ⟨1120000000, 1120000000⟩, ⟨1124444444, 1120000000⟩⟩⟩,
  ⟨⟨![7330, 8452, 8842, 9869, 15907], 14⟩, ⟨⟨1230000000, 1250000000⟩, ⟨1248888890, 1244444440⟩, ⟨1126666666, 1120000000⟩, ⟨1124444444, 1118222222⟩⟩⟩,
  ⟨⟨![5734, 6601, 7033, 7321, 12911], 11⟩, ⟨⟨1270000000, 1270000000⟩, ⟨1251111112, 1246666662⟩, ⟨1133333332, 1120000000⟩, ⟨1124444444, 1116444444⟩⟩⟩]

theorem compactSamplesD5Chunk068_component0_pos : compactSamplesD5Chunk068.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk068_component0_neg : compactSamplesD5Chunk068.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk068_component0 : compactSamplesD5Chunk068.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk068_component0_pos compactSamplesD5Chunk068_component0_neg

theorem compactSamplesD5Chunk068_component1_pos : compactSamplesD5Chunk068.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk068_component1_neg : compactSamplesD5Chunk068.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk068_component1 : compactSamplesD5Chunk068.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk068_component1_pos compactSamplesD5Chunk068_component1_neg

theorem compactSamplesD5Chunk068_component2_pos : compactSamplesD5Chunk068.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk068_component2_neg : compactSamplesD5Chunk068.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk068_component2 : compactSamplesD5Chunk068.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk068_component2_pos compactSamplesD5Chunk068_component2_neg

theorem compactSamplesD5Chunk068_component3_pos : compactSamplesD5Chunk068.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk068_component3_neg : compactSamplesD5Chunk068.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk068_component3 : compactSamplesD5Chunk068.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk068_component3_pos compactSamplesD5Chunk068_component3_neg

theorem compactSamplesD5Chunk068_checked : compactSamplesD5Chunk068.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk068_component0 compactSamplesD5Chunk068_component1 compactSamplesD5Chunk068_component2 compactSamplesD5Chunk068_component3

end Goldbach.DS6.Finite
