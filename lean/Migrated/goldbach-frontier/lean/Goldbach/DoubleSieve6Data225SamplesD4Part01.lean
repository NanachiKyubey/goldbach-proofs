import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD4Chunk001 : List (CompactSampleData 4) := [
  ⟨⟨![3361, 3375, 3382, 11482], 6⟩, ⟨⟨1450000000, 1460000000⟩, ⟨1546666664, 1546666662⟩, ⟨1460000000, 1440000000⟩, ⟨1440000000, 1424888898⟩⟩⟩,
  ⟨⟨![3020, 3312, 3368, 11900], 6⟩, ⟨⟨1450000000, 1460000000⟩, ⟨1546666664, 1546666662⟩, ⟨1440000000, 1420000000⟩, ⟨1440000000, 1424888898⟩⟩⟩,
  ⟨⟨![4087, 4249, 4370, 16094], 8⟩, ⟨⟨1460000000, 1460000000⟩, ⟨1546666664, 1546666662⟩, ⟨1440000000, 1410000000⟩, ⟨1440000000, 1424888898⟩⟩⟩,
  ⟨⟨![2180, 2208, 2250, 7762], 4⟩, ⟨⟨1440000000, 1460000000⟩, ⟨1546666664, 1546666662⟩, ⟨1440000000, 1430000000⟩, ⟨1440000000, 1424888898⟩⟩⟩]

theorem compactSamplesD4Chunk001_component0_pos : compactSamplesD4Chunk001.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk001_component0_neg : compactSamplesD4Chunk001.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk001_component0 : compactSamplesD4Chunk001.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk001_component0_pos compactSamplesD4Chunk001_component0_neg

theorem compactSamplesD4Chunk001_component1_pos : compactSamplesD4Chunk001.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk001_component1_neg : compactSamplesD4Chunk001.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk001_component1 : compactSamplesD4Chunk001.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk001_component1_pos compactSamplesD4Chunk001_component1_neg

theorem compactSamplesD4Chunk001_component2_pos : compactSamplesD4Chunk001.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk001_component2_neg : compactSamplesD4Chunk001.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk001_component2 : compactSamplesD4Chunk001.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk001_component2_pos compactSamplesD4Chunk001_component2_neg

theorem compactSamplesD4Chunk001_component3_pos : compactSamplesD4Chunk001.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk001_component3_neg : compactSamplesD4Chunk001.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk001_component3 : compactSamplesD4Chunk001.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk001_component3_pos compactSamplesD4Chunk001_component3_neg

theorem compactSamplesD4Chunk001_checked : compactSamplesD4Chunk001.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk001_component0 compactSamplesD4Chunk001_component1 compactSamplesD4Chunk001_component2 compactSamplesD4Chunk001_component3

def compactSamplesD4Chunk002 : List (CompactSampleData 4) := [
  ⟨⟨![4437, 4479, 4500, 15384], 8⟩, ⟨⟨1430000000, 1460000000⟩, ⟨1546666664, 1546666662⟩, ⟨1440000000, 1440000000⟩, ⟨1440000000, 1424888898⟩⟩⟩,
  ⟨⟨![3925, 4087, 4282, 16506], 8⟩, ⟨⟨1460000000, 1460000000⟩, ⟨1546666664, 1546666662⟩, ⟨1440000000, 1440000000⟩, ⟨1440000000, 1429333342⟩⟩⟩,
  ⟨⟨![2222, 2250, 3684, 6244], 4⟩, ⟨⟨980000000, 980000000⟩, ⟨1048888888, 1044444442⟩, ⟨960000000, 960000000⟩, ⟨960000000, 942222226⟩⟩⟩,
  ⟨⟨![4036, 4296, 6746, 13722], 8⟩, ⟨⟨980000000, 980000000⟩, ⟨1048888888, 1048888886⟩, ⟨960000000, 960000000⟩, ⟨960000000, 960000004⟩⟩⟩]

theorem compactSamplesD4Chunk002_component0_pos : compactSamplesD4Chunk002.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk002_component0_neg : compactSamplesD4Chunk002.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk002_component0 : compactSamplesD4Chunk002.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk002_component0_pos compactSamplesD4Chunk002_component0_neg

theorem compactSamplesD4Chunk002_component1_pos : compactSamplesD4Chunk002.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk002_component1_neg : compactSamplesD4Chunk002.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk002_component1 : compactSamplesD4Chunk002.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk002_component1_pos compactSamplesD4Chunk002_component1_neg

theorem compactSamplesD4Chunk002_component2_pos : compactSamplesD4Chunk002.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk002_component2_neg : compactSamplesD4Chunk002.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk002_component2 : compactSamplesD4Chunk002.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk002_component2_pos compactSamplesD4Chunk002_component2_neg

theorem compactSamplesD4Chunk002_component3_pos : compactSamplesD4Chunk002.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk002_component3_neg : compactSamplesD4Chunk002.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk002_component3 : compactSamplesD4Chunk002.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk002_component3_pos compactSamplesD4Chunk002_component3_neg

theorem compactSamplesD4Chunk002_checked : compactSamplesD4Chunk002.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk002_component0 compactSamplesD4Chunk002_component1 compactSamplesD4Chunk002_component2 compactSamplesD4Chunk002_component3

def compactSamplesD4Chunk003 : List (CompactSampleData 4) := [
  ⟨⟨![3312, 3368, 4816, 10104], 6⟩, ⟨⟨980000000, 980000000⟩, ⟨1048888888, 1048888886⟩, ⟨960000000, 960000000⟩, ⟨960000000, 960000004⟩⟩⟩,
  ⟨⟨![4036, 4296, 5604, 14864], 8⟩, ⟨⟨1000000000, 1000000000⟩, ⟨1048888888, 1048888886⟩, ⟨980000000, 960000000⟩, ⟨960000000, 949333338⟩⟩⟩,
  ⟨⟨![4423, 4493, 4918, 14966], 8⟩, ⟨⟨1000000000, 1000000000⟩, ⟨1048888888, 1048888886⟩, ⟨980000000, 960000000⟩, ⟨960000000, 949333338⟩⟩⟩,
  ⟨⟨![2932, 3238, 3544, 11886], 6⟩, ⟨⟨990000000, 1000000000⟩, ⟨1048888888, 1048888886⟩, ⟨960000000, 950000000⟩, ⟨960000000, 949333338⟩⟩⟩]

theorem compactSamplesD4Chunk003_component0_pos : compactSamplesD4Chunk003.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk003_component0_neg : compactSamplesD4Chunk003.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk003_component0 : compactSamplesD4Chunk003.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk003_component0_pos compactSamplesD4Chunk003_component0_neg

theorem compactSamplesD4Chunk003_component1_pos : compactSamplesD4Chunk003.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk003_component1_neg : compactSamplesD4Chunk003.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk003_component1 : compactSamplesD4Chunk003.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk003_component1_pos compactSamplesD4Chunk003_component1_neg

theorem compactSamplesD4Chunk003_component2_pos : compactSamplesD4Chunk003.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk003_component2_neg : compactSamplesD4Chunk003.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk003_component2 : compactSamplesD4Chunk003.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk003_component2_pos compactSamplesD4Chunk003_component2_neg

theorem compactSamplesD4Chunk003_component3_pos : compactSamplesD4Chunk003.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk003_component3_neg : compactSamplesD4Chunk003.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk003_component3 : compactSamplesD4Chunk003.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk003_component3_pos compactSamplesD4Chunk003_component3_neg

theorem compactSamplesD4Chunk003_checked : compactSamplesD4Chunk003.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk003_component0 compactSamplesD4Chunk003_component1 compactSamplesD4Chunk003_component2 compactSamplesD4Chunk003_component3

def compactSamplesD4Chunk004 : List (CompactSampleData 4) := [
  ⟨⟨![1967, 2041, 2338, 8054], 4⟩, ⟨⟨1000000000, 1000000000⟩, ⟨1048888888, 1048888886⟩, ⟨960000000, 940000000⟩, ⟨960000000, 949333338⟩⟩⟩,
  ⟨⟨![4574, 4834, 5548, 17444], 9⟩, ⟨⟨980000000, 1000000000⟩, ⟨1048888888, 1048888886⟩, ⟨960000000, 960000000⟩, ⟨960000000, 949333338⟩⟩⟩,
  ⟨⟨![3291, 3361, 3424, 11524], 6⟩, ⟨⟨980000000, 1000000000⟩, ⟨1048888888, 1048888886⟩, ⟨960000000, 960000000⟩, ⟨960000000, 949333338⟩⟩⟩,
  ⟨⟨![1893, 1967, 2338, 8202], 4⟩, ⟨⟨1000000000, 1000000000⟩, ⟨1048888888, 1048888886⟩, ⟨960000000, 960000000⟩, ⟨960000000, 954293654⟩⟩⟩]

theorem compactSamplesD4Chunk004_component0_pos : compactSamplesD4Chunk004.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk004_component0_neg : compactSamplesD4Chunk004.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk004_component0 : compactSamplesD4Chunk004.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk004_component0_pos compactSamplesD4Chunk004_component0_neg

theorem compactSamplesD4Chunk004_component1_pos : compactSamplesD4Chunk004.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk004_component1_neg : compactSamplesD4Chunk004.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk004_component1 : compactSamplesD4Chunk004.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk004_component1_pos compactSamplesD4Chunk004_component1_neg

theorem compactSamplesD4Chunk004_component2_pos : compactSamplesD4Chunk004.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk004_component2_neg : compactSamplesD4Chunk004.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk004_component2 : compactSamplesD4Chunk004.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk004_component2_pos compactSamplesD4Chunk004_component2_neg

theorem compactSamplesD4Chunk004_component3_pos : compactSamplesD4Chunk004.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk004_component3_neg : compactSamplesD4Chunk004.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk004_component3 : compactSamplesD4Chunk004.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk004_component3_pos compactSamplesD4Chunk004_component3_neg

theorem compactSamplesD4Chunk004_checked : compactSamplesD4Chunk004.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk004_component0 compactSamplesD4Chunk004_component1 compactSamplesD4Chunk004_component2 compactSamplesD4Chunk004_component3

end Goldbach.DS6.Finite
