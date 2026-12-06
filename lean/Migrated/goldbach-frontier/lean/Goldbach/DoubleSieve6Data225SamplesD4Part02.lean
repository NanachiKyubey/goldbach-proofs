import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD4Chunk005 : List (CompactSampleData 4) := [
  ⟨⟨![3159, 3317, 6476, 8648], 6⟩, ⟨⟨1040000000, 1040000000⟩, ⟨1057777780, 1044444442⟩, ⟨960000000, 960000000⟩, ⟨966666666, 964444450⟩⟩⟩,
  ⟨⟨![3312, 3368, 6374, 8546], 6⟩, ⟨⟨1040000000, 1040000000⟩, ⟨1057777780, 1044444442⟩, ⟨960000000, 960000000⟩, ⟨966666666, 964444450⟩⟩⟩,
  ⟨⟨![3020, 3280, 6258, 9042], 6⟩, ⟨⟨1010000000, 1010000000⟩, ⟨1044444444, 1039999998⟩, ⟨960000000, 960000000⟩, ⟨962222222, 951111116⟩⟩⟩,
  ⟨⟨![3108, 3266, 5980, 9246], 6⟩, ⟨⟨980000000, 980000000⟩, ⟨1040000000, 1039999998⟩, ⟨960000000, 960000000⟩, ⟨962222222, 946666674⟩⟩⟩]

theorem compactSamplesD4Chunk005_component0_pos : compactSamplesD4Chunk005.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk005_component0_neg : compactSamplesD4Chunk005.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk005_component0 : compactSamplesD4Chunk005.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk005_component0_pos compactSamplesD4Chunk005_component0_neg

theorem compactSamplesD4Chunk005_component1_pos : compactSamplesD4Chunk005.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk005_component1_neg : compactSamplesD4Chunk005.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk005_component1 : compactSamplesD4Chunk005.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk005_component1_pos compactSamplesD4Chunk005_component1_neg

theorem compactSamplesD4Chunk005_component2_pos : compactSamplesD4Chunk005.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk005_component2_neg : compactSamplesD4Chunk005.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk005_component2 : compactSamplesD4Chunk005.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk005_component2_pos compactSamplesD4Chunk005_component2_neg

theorem compactSamplesD4Chunk005_component3_pos : compactSamplesD4Chunk005.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk005_component3_neg : compactSamplesD4Chunk005.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk005_component3 : compactSamplesD4Chunk005.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk005_component3_pos compactSamplesD4Chunk005_component3_neg

theorem compactSamplesD4Chunk005_checked : compactSamplesD4Chunk005.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk005_component0 compactSamplesD4Chunk005_component1 compactSamplesD4Chunk005_component2 compactSamplesD4Chunk005_component3

def compactSamplesD4Chunk006 : List (CompactSampleData 4) := [
  ⟨⟨![3085, 3215, 6388, 8912], 6⟩, ⟨⟨1040000000, 1040000000⟩, ⟨1048888888, 1039999998⟩, ⟨960000000, 960000000⟩, ⟨962222222, 955555558⟩⟩⟩,
  ⟨⟨![2194, 2250, 4050, 5906], 4⟩, ⟨⟨1010000000, 1010000000⟩, ⟨1044444444, 1039999998⟩, ⟨960000000, 960000000⟩, ⟨962222222, 951111116⟩⟩⟩,
  ⟨⟨![3312, 3368, 5804, 9116], 6⟩, ⟨⟨980000000, 980000000⟩, ⟨1040000000, 1039999998⟩, ⟨960000000, 960000000⟩, ⟨962222222, 946666674⟩⟩⟩,
  ⟨⟨![2208, 2236, 4078, 5878], 4⟩, ⟨⟨1040000000, 1040000000⟩, ⟨1048888888, 1039999998⟩, ⟨960000000, 960000000⟩, ⟨962222222, 955555558⟩⟩⟩]

theorem compactSamplesD4Chunk006_component0_pos : compactSamplesD4Chunk006.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk006_component0_neg : compactSamplesD4Chunk006.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk006_component0 : compactSamplesD4Chunk006.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk006_component0_pos compactSamplesD4Chunk006_component0_neg

theorem compactSamplesD4Chunk006_component1_pos : compactSamplesD4Chunk006.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk006_component1_neg : compactSamplesD4Chunk006.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk006_component1 : compactSamplesD4Chunk006.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk006_component1_pos compactSamplesD4Chunk006_component1_neg

theorem compactSamplesD4Chunk006_component2_pos : compactSamplesD4Chunk006.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk006_component2_neg : compactSamplesD4Chunk006.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk006_component2 : compactSamplesD4Chunk006.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk006_component2_pos compactSamplesD4Chunk006_component2_neg

theorem compactSamplesD4Chunk006_component3_pos : compactSamplesD4Chunk006.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk006_component3_neg : compactSamplesD4Chunk006.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk006_component3 : compactSamplesD4Chunk006.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk006_component3_pos compactSamplesD4Chunk006_component3_neg

theorem compactSamplesD4Chunk006_checked : compactSamplesD4Chunk006.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk006_component0 compactSamplesD4Chunk006_component1 compactSamplesD4Chunk006_component2 compactSamplesD4Chunk006_component3

def compactSamplesD4Chunk007 : List (CompactSampleData 4) := [
  ⟨⟨![2946, 3178, 5818, 9658], 6⟩, ⟨⟨980000000, 980000000⟩, ⟨1040000000, 1039999998⟩, ⟨960000000, 960000000⟩, ⟨962222222, 962222230⟩⟩⟩,
  ⟨⟨![3020, 3280, 7585, 7715], 6⟩, ⟨⟨1020000000, 1020000000⟩, ⟨1048888888, 1039999996⟩, ⟨960000000, 960000000⟩, ⟨968888888, 968888894⟩⟩⟩,
  ⟨⟨![4551, 4811, 10674, 12364], 9⟩, ⟨⟨1020000000, 1020000000⟩, ⟨1048888888, 1039999996⟩, ⟨960000000, 960000000⟩, ⟨968888888, 968888894⟩⟩⟩,
  ⟨⟨![2194, 2250, 4964, 4992], 4⟩, ⟨⟨1020000000, 1020000000⟩, ⟨1048888888, 1039999996⟩, ⟨960000000, 960000000⟩, ⟨968888888, 968888894⟩⟩⟩]

theorem compactSamplesD4Chunk007_component0_pos : compactSamplesD4Chunk007.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk007_component0_neg : compactSamplesD4Chunk007.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk007_component0 : compactSamplesD4Chunk007.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk007_component0_pos compactSamplesD4Chunk007_component0_neg

theorem compactSamplesD4Chunk007_component1_pos : compactSamplesD4Chunk007.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk007_component1_neg : compactSamplesD4Chunk007.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk007_component1 : compactSamplesD4Chunk007.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk007_component1_pos compactSamplesD4Chunk007_component1_neg

theorem compactSamplesD4Chunk007_component2_pos : compactSamplesD4Chunk007.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk007_component2_neg : compactSamplesD4Chunk007.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk007_component2 : compactSamplesD4Chunk007.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk007_component2_pos compactSamplesD4Chunk007_component2_neg

theorem compactSamplesD4Chunk007_component3_pos : compactSamplesD4Chunk007.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk007_component3_neg : compactSamplesD4Chunk007.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk007_component3 : compactSamplesD4Chunk007.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk007_component3_pos compactSamplesD4Chunk007_component3_neg

theorem compactSamplesD4Chunk007_checked : compactSamplesD4Chunk007.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk007_component0 compactSamplesD4Chunk007_component1 compactSamplesD4Chunk007_component2 compactSamplesD4Chunk007_component3

def compactSamplesD4Chunk008 : List (CompactSampleData 4) := [
  ⟨⟨![3312, 3368, 7028, 7892], 6⟩, ⟨⟨1020000000, 1020000000⟩, ⟨1048888888, 1039999996⟩, ⟨960000000, 960000000⟩, ⟨968888888, 968888894⟩⟩⟩,
  ⟨⟨![1907, 2009, 4518, 5966], 4⟩, ⟨⟨1020000000, 1020000000⟩, ⟨1039999996, 1035555552⟩, ⟨960000000, 960000000⟩, ⟨964444444, 960000002⟩⟩⟩,
  ⟨⟨![3090, 5400, 5512, 7598], 6⟩, ⟨⟨550000000, 550000000⟩, ⟨555555554, 551111110⟩, ⟨480000000, 480000000⟩, ⟨488888888, 480000000⟩⟩⟩,
  ⟨⟨![4120, 6545, 7131, 11004], 8⟩, ⟨⟨550000000, 550000000⟩, ⟨560000000, 551111110⟩, ⟨480000000, 480000000⟩, ⟨488888888, 484444446⟩⟩⟩]

theorem compactSamplesD4Chunk008_component0_pos : compactSamplesD4Chunk008.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD4Chunk008_component0_neg : compactSamplesD4Chunk008.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD4Chunk008_component0 : compactSamplesD4Chunk008.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk008_component0_pos compactSamplesD4Chunk008_component0_neg

theorem compactSamplesD4Chunk008_component1_pos : compactSamplesD4Chunk008.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD4Chunk008_component1_neg : compactSamplesD4Chunk008.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD4Chunk008_component1 : compactSamplesD4Chunk008.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk008_component1_pos compactSamplesD4Chunk008_component1_neg

theorem compactSamplesD4Chunk008_component2_pos : compactSamplesD4Chunk008.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD4Chunk008_component2_neg : compactSamplesD4Chunk008.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD4Chunk008_component2 : compactSamplesD4Chunk008.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk008_component2_pos compactSamplesD4Chunk008_component2_neg

theorem compactSamplesD4Chunk008_component3_pos : compactSamplesD4Chunk008.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD4Chunk008_component3_neg : compactSamplesD4Chunk008.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD4Chunk008_component3 : compactSamplesD4Chunk008.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD4Chunk008_component3_pos compactSamplesD4Chunk008_component3_neg

theorem compactSamplesD4Chunk008_checked : compactSamplesD4Chunk008.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD4Chunk008_component0 compactSamplesD4Chunk008_component1 compactSamplesD4Chunk008_component2 compactSamplesD4Chunk008_component3

end Goldbach.DS6.Finite
