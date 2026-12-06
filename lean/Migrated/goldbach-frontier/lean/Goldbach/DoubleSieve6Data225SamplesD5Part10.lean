import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD5Chunk037 : List (CompactSampleData 5) := [
  ⟨⟨![7176, 7288, 8304, 11422, 12610], 13⟩, ⟨⟨2320000000, 2260000000⟩, ⟨2424444444, 2395555550⟩, ⟨2240000000, 2240000000⟩, ⟨2243333334, 2218222234⟩⟩⟩,
  ⟨⟨![4388, 4500, 5709, 6103, 8100], 8⟩, ⟨⟨2270000000, 2270000000⟩, ⟨2415555556, 2397777772⟩, ⟨2240000000, 2240000000⟩, ⟨2244444446, 2231111120⟩⟩⟩,
  ⟨⟨![4388, 4500, 5020, 6792, 8100], 8⟩, ⟨⟨2310000000, 2290000000⟩, ⟨2420000000, 2399999994⟩, ⟨2240000000, 2240000000⟩, ⟨2243333334, 2222666676⟩⟩⟩]

theorem compactSamplesD5Chunk037_component0_pos : compactSamplesD5Chunk037.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk037_component0_neg : compactSamplesD5Chunk037.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk037_component0 : compactSamplesD5Chunk037.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk037_component0_pos compactSamplesD5Chunk037_component0_neg

theorem compactSamplesD5Chunk037_component1_pos : compactSamplesD5Chunk037.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk037_component1_neg : compactSamplesD5Chunk037.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk037_component1 : compactSamplesD5Chunk037.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk037_component1_pos compactSamplesD5Chunk037_component1_neg

theorem compactSamplesD5Chunk037_component2_pos : compactSamplesD5Chunk037.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk037_component2_neg : compactSamplesD5Chunk037.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk037_component2 : compactSamplesD5Chunk037.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk037_component2_pos compactSamplesD5Chunk037_component2_neg

theorem compactSamplesD5Chunk037_component3_pos : compactSamplesD5Chunk037.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk037_component3_neg : compactSamplesD5Chunk037.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk037_component3 : compactSamplesD5Chunk037.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk037_component3_pos compactSamplesD5Chunk037_component3_neg

theorem compactSamplesD5Chunk037_checked : compactSamplesD5Chunk037.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk037_component0 compactSamplesD5Chunk037_component1 compactSamplesD5Chunk037_component2 compactSamplesD5Chunk037_component3

def compactSamplesD5Chunk038 : List (CompactSampleData 5) := [
  ⟨⟨![5534, 5618, 7008, 7328, 10512], 10⟩, ⟨⟨2260000000, 2300000000⟩, ⟨2411111112, 2402222216⟩, ⟨2240000000, 2240000000⟩, ⟨2244444446, 2235555562⟩⟩⟩,
  ⟨⟨![6624, 6736, 7516, 9604, 12720], 12⟩, ⟨⟨2300000000, 2320000000⟩, ⟨2415555556, 2404444438⟩, ⟨2240000000, 2240000000⟩, ⟨2243333334, 2227111118⟩⟩⟩,
  ⟨⟨![2343, 2784, 3108, 3154, 6611], 5⟩, ⟨⟨2380000000, 2340000000⟩, ⟨2408888888, 2404444436⟩, ⟨2246666666, 2220000000⟩, ⟨2244444444, 2225777786⟩⟩⟩]

theorem compactSamplesD5Chunk038_component0_pos : compactSamplesD5Chunk038.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk038_component0_neg : compactSamplesD5Chunk038.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk038_component0 : compactSamplesD5Chunk038.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk038_component0_pos compactSamplesD5Chunk038_component0_neg

theorem compactSamplesD5Chunk038_component1_pos : compactSamplesD5Chunk038.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk038_component1_neg : compactSamplesD5Chunk038.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk038_component1 : compactSamplesD5Chunk038.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk038_component1_pos compactSamplesD5Chunk038_component1_neg

theorem compactSamplesD5Chunk038_component2_pos : compactSamplesD5Chunk038.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk038_component2_neg : compactSamplesD5Chunk038.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk038_component2 : compactSamplesD5Chunk038.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk038_component2_pos compactSamplesD5Chunk038_component2_neg

theorem compactSamplesD5Chunk038_component3_pos : compactSamplesD5Chunk038.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk038_component3_neg : compactSamplesD5Chunk038.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk038_component3 : compactSamplesD5Chunk038.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk038_component3_pos compactSamplesD5Chunk038_component3_neg

theorem compactSamplesD5Chunk038_checked : compactSamplesD5Chunk038.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk038_component0 compactSamplesD5Chunk038_component1 compactSamplesD5Chunk038_component2 compactSamplesD5Chunk038_component3

def compactSamplesD5Chunk039 : List (CompactSampleData 5) := [
  ⟨⟨![2468, 2542, 2904, 2941, 7145], 5⟩, ⟨⟨2440000000, 2360000000⟩, ⟨2415555556, 2406666658⟩, ⟨2253333332, 2200000000⟩, ⟨2244444444, 2224000010⟩⟩⟩,
  ⟨⟨![2394, 2468, 2904, 3015, 7219], 5⟩, ⟨⟨2400000000, 2360000000⟩, ⟨2411111112, 2406666658⟩, ⟨2253333332, 2220000000⟩, ⟨2244444444, 2224515882⟩⟩⟩,
  ⟨⟨![2357, 2431, 2941, 3015, 7256], 5⟩, ⟨⟨2360000000, 2360000000⟩, ⟨2406666668, 2406666658⟩, ⟨2253333332, 2240000000⟩, ⟨2244444444, 2225031754⟩⟩⟩]

theorem compactSamplesD5Chunk039_component0_pos : compactSamplesD5Chunk039.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk039_component0_neg : compactSamplesD5Chunk039.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk039_component0 : compactSamplesD5Chunk039.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk039_component0_pos compactSamplesD5Chunk039_component0_neg

theorem compactSamplesD5Chunk039_component1_pos : compactSamplesD5Chunk039.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk039_component1_neg : compactSamplesD5Chunk039.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk039_component1 : compactSamplesD5Chunk039.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk039_component1_pos compactSamplesD5Chunk039_component1_neg

theorem compactSamplesD5Chunk039_component2_pos : compactSamplesD5Chunk039.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk039_component2_neg : compactSamplesD5Chunk039.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk039_component2 : compactSamplesD5Chunk039.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk039_component2_pos compactSamplesD5Chunk039_component2_neg

theorem compactSamplesD5Chunk039_component3_pos : compactSamplesD5Chunk039.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk039_component3_neg : compactSamplesD5Chunk039.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk039_component3 : compactSamplesD5Chunk039.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk039_component3_pos compactSamplesD5Chunk039_component3_neg

theorem compactSamplesD5Chunk039_checked : compactSamplesD5Chunk039.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk039_component0 compactSamplesD5Chunk039_component1 compactSamplesD5Chunk039_component2 compactSamplesD5Chunk039_component3

def compactSamplesD5Chunk040 : List (CompactSampleData 5) := [
  ⟨⟨![2431, 2579, 2904, 3015, 7071], 5⟩, ⟨⟨2430000000, 2360000000⟩, ⟨2415555556, 2406666658⟩, ⟨2253333332, 2210000000⟩, ⟨2244444444, 2224000010⟩⟩⟩,
  ⟨⟨![2357, 2505, 2904, 3089, 7145], 5⟩, ⟨⟨2390000000, 2360000000⟩, ⟨2411111112, 2406666658⟩, ⟨2253333332, 2230000000⟩, ⟨2244444444, 2224515882⟩⟩⟩,
  ⟨⟨![5275, 5994, 6504, 6698, 15129], 11⟩, ⟨⟨2420000000, 2360000000⟩, ⟨2415555556, 2406666658⟩, ⟨2253333332, 2220000000⟩, ⟨2244444444, 2224000010⟩⟩⟩]

theorem compactSamplesD5Chunk040_component0_pos : compactSamplesD5Chunk040.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk040_component0_neg : compactSamplesD5Chunk040.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk040_component0 : compactSamplesD5Chunk040.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk040_component0_pos compactSamplesD5Chunk040_component0_neg

theorem compactSamplesD5Chunk040_component1_pos : compactSamplesD5Chunk040.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk040_component1_neg : compactSamplesD5Chunk040.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk040_component1 : compactSamplesD5Chunk040.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk040_component1_pos compactSamplesD5Chunk040_component1_neg

theorem compactSamplesD5Chunk040_component2_pos : compactSamplesD5Chunk040.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk040_component2_neg : compactSamplesD5Chunk040.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk040_component2 : compactSamplesD5Chunk040.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk040_component2_pos compactSamplesD5Chunk040_component2_neg

theorem compactSamplesD5Chunk040_component3_pos : compactSamplesD5Chunk040.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk040_component3_neg : compactSamplesD5Chunk040.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk040_component3 : compactSamplesD5Chunk040.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk040_component3_pos compactSamplesD5Chunk040_component3_neg

theorem compactSamplesD5Chunk040_checked : compactSamplesD5Chunk040.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk040_component0 compactSamplesD5Chunk040_component1 compactSamplesD5Chunk040_component2 compactSamplesD5Chunk040_component3

end Goldbach.DS6.Finite
