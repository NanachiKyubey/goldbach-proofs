import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD5Chunk045 : List (CompactSampleData 5) := [
  ⟨⟨![7130, 7520, 8740, 11052, 15958], 14⟩, ⟨⟨2280000000, 2300000000⟩, ⟨2399999998, 2399999992⟩, ⟨2240000000, 2240000000⟩, ⟨2244444444, 2233777784⟩⟩⟩,
  ⟨⟨![9538, 10132, 12282, 13670, 22778], 19⟩, ⟨⟨2320000000, 2320000000⟩, ⟨2402222220, 2402222214⟩, ⟨2240000000, 2240000000⟩, ⟨2244444444, 2227555562⟩⟩⟩,
  ⟨⟨![7065, 7618, 8649, 9239, 17829], 14⟩, ⟨⟨2360000000, 2340000000⟩, ⟨2408888888, 2404444436⟩, ⟨2246666666, 2240000000⟩, ⟨2244444444, 2225777786⟩⟩⟩]

theorem compactSamplesD5Chunk045_component0_pos : compactSamplesD5Chunk045.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk045_component0_neg : compactSamplesD5Chunk045.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk045_component0 : compactSamplesD5Chunk045.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk045_component0_pos compactSamplesD5Chunk045_component0_neg

theorem compactSamplesD5Chunk045_component1_pos : compactSamplesD5Chunk045.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk045_component1_neg : compactSamplesD5Chunk045.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk045_component1 : compactSamplesD5Chunk045.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk045_component1_pos compactSamplesD5Chunk045_component1_neg

theorem compactSamplesD5Chunk045_component2_pos : compactSamplesD5Chunk045.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk045_component2_neg : compactSamplesD5Chunk045.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk045_component2 : compactSamplesD5Chunk045.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk045_component2_pos compactSamplesD5Chunk045_component2_neg

theorem compactSamplesD5Chunk045_component3_pos : compactSamplesD5Chunk045.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk045_component3_neg : compactSamplesD5Chunk045.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk045_component3 : compactSamplesD5Chunk045.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk045_component3_pos compactSamplesD5Chunk045_component3_neg

theorem compactSamplesD5Chunk045_checked : compactSamplesD5Chunk045.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk045_component0 compactSamplesD5Chunk045_component1 compactSamplesD5Chunk045_component2 compactSamplesD5Chunk045_component3

def compactSamplesD5Chunk046 : List (CompactSampleData 5) := [
  ⟨⟨![6689, 6908, 7842, 8246, 17115], 13⟩, ⟨⟨2400000000, 2360000000⟩, ⟨2415555556, 2406666658⟩, ⟨2253333332, 2240000000⟩, ⟨2244444444, 2224000010⟩⟩⟩,
  ⟨⟨![2788, 2816, 3410, 3438, 5548], 5⟩, ⟨⟨2240000000, 2280000000⟩, ⟨2397777776, 2397777770⟩, ⟨2240000000, 2240000000⟩, ⟨2244444444, 2240000006⟩⟩⟩,
  ⟨⟨![5534, 5618, 6124, 7266, 11458], 10⟩, ⟨⟨2280000000, 2300000000⟩, ⟨2399999998, 2399999992⟩, ⟨2240000000, 2240000000⟩, ⟨2244444444, 2233777784⟩⟩⟩]

theorem compactSamplesD5Chunk046_component0_pos : compactSamplesD5Chunk046.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk046_component0_neg : compactSamplesD5Chunk046.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk046_component0 : compactSamplesD5Chunk046.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk046_component0_pos compactSamplesD5Chunk046_component0_neg

theorem compactSamplesD5Chunk046_component1_pos : compactSamplesD5Chunk046.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk046_component1_neg : compactSamplesD5Chunk046.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk046_component1 : compactSamplesD5Chunk046.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk046_component1_pos compactSamplesD5Chunk046_component1_neg

theorem compactSamplesD5Chunk046_component2_pos : compactSamplesD5Chunk046.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk046_component2_neg : compactSamplesD5Chunk046.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk046_component2 : compactSamplesD5Chunk046.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk046_component2_pos compactSamplesD5Chunk046_component2_neg

theorem compactSamplesD5Chunk046_component3_pos : compactSamplesD5Chunk046.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk046_component3_neg : compactSamplesD5Chunk046.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk046_component3 : compactSamplesD5Chunk046.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk046_component3_pos compactSamplesD5Chunk046_component3_neg

theorem compactSamplesD5Chunk046_checked : compactSamplesD5Chunk046.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk046_component0 compactSamplesD5Chunk046_component1 compactSamplesD5Chunk046_component2 compactSamplesD5Chunk046_component3

def compactSamplesD5Chunk047 : List (CompactSampleData 5) := [
  ⟨⟨![5520, 5604, 6196, 6674, 12006], 10⟩, ⟨⟨2320000000, 2320000000⟩, ⟨2402222220, 2402222214⟩, ⟨2240000000, 2240000000⟩, ⟨2244444444, 2227555562⟩⟩⟩,
  ⟨⟨![4388, 4500, 4753, 5203, 9956], 8⟩, ⟨⟨2360000000, 2340000000⟩, ⟨2408888888, 2404444436⟩, ⟨2246666666, 2240000000⟩, ⟨2244444444, 2225777786⟩⟩⟩,
  ⟨⟨![4968, 5052, 5254, 5574, 11552], 9⟩, ⟨⟨2400000000, 2360000000⟩, ⟨2415555556, 2406666658⟩, ⟨2253333332, 2240000000⟩, ⟨2244444444, 2224000010⟩⟩⟩]

theorem compactSamplesD5Chunk047_component0_pos : compactSamplesD5Chunk047.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk047_component0_neg : compactSamplesD5Chunk047.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk047_component0 : compactSamplesD5Chunk047.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk047_component0_pos compactSamplesD5Chunk047_component0_neg

theorem compactSamplesD5Chunk047_component1_pos : compactSamplesD5Chunk047.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk047_component1_neg : compactSamplesD5Chunk047.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk047_component1 : compactSamplesD5Chunk047.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk047_component1_pos compactSamplesD5Chunk047_component1_neg

theorem compactSamplesD5Chunk047_component2_pos : compactSamplesD5Chunk047.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk047_component2_neg : compactSamplesD5Chunk047.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk047_component2 : compactSamplesD5Chunk047.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk047_component2_pos compactSamplesD5Chunk047_component2_neg

theorem compactSamplesD5Chunk047_component3_pos : compactSamplesD5Chunk047.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk047_component3_neg : compactSamplesD5Chunk047.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk047_component3 : compactSamplesD5Chunk047.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk047_component3_pos compactSamplesD5Chunk047_component3_neg

theorem compactSamplesD5Chunk047_checked : compactSamplesD5Chunk047.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk047_component0 compactSamplesD5Chunk047_component1 compactSamplesD5Chunk047_component2 compactSamplesD5Chunk047_component3

def compactSamplesD5Chunk048 : List (CompactSampleData 5) := [
  ⟨⟨![2357, 2431, 2867, 2941, 7404], 5⟩, ⟨⟨2360000000, 2360000000⟩, ⟨2397777776, 2402222214⟩, ⟨2253333332, 2240000000⟩, ⟨2240000000, 2216142862⟩⟩⟩,
  ⟨⟨![3651, 3697, 4008, 6899, 6945], 7⟩, ⟨⟨2360000000, 2240000000⟩, ⟨2408888888, 2386666662⟩, ⟨2240000000, 2220000000⟩, ⟨2245920636, 2205261920⟩⟩⟩,
  ⟨⟨![5581, 5701, 6346, 10745, 11227], 11⟩, ⟨⟨2340000000, 2260000000⟩, ⟨2406666666, 2386666662⟩, ⟨2240000000, 2220000000⟩, ⟨2246293652, 2220817476⟩⟩⟩]

theorem compactSamplesD5Chunk048_component0_pos : compactSamplesD5Chunk048.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk048_component0_neg : compactSamplesD5Chunk048.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk048_component0 : compactSamplesD5Chunk048.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk048_component0_pos compactSamplesD5Chunk048_component0_neg

theorem compactSamplesD5Chunk048_component1_pos : compactSamplesD5Chunk048.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk048_component1_neg : compactSamplesD5Chunk048.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk048_component1 : compactSamplesD5Chunk048.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk048_component1_pos compactSamplesD5Chunk048_component1_neg

theorem compactSamplesD5Chunk048_component2_pos : compactSamplesD5Chunk048.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk048_component2_neg : compactSamplesD5Chunk048.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk048_component2 : compactSamplesD5Chunk048.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk048_component2_pos compactSamplesD5Chunk048_component2_neg

theorem compactSamplesD5Chunk048_component3_pos : compactSamplesD5Chunk048.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk048_component3_neg : compactSamplesD5Chunk048.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk048_component3 : compactSamplesD5Chunk048.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk048_component3_pos compactSamplesD5Chunk048_component3_neg

theorem compactSamplesD5Chunk048_checked : compactSamplesD5Chunk048.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk048_component0 compactSamplesD5Chunk048_component1 compactSamplesD5Chunk048_component2 compactSamplesD5Chunk048_component3

end Goldbach.DS6.Finite
