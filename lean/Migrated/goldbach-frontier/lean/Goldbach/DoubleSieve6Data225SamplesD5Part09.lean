import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD5Chunk033 : List (CompactSampleData 5) := [
  ⟨⟨![3468, 3556, 5312, 5488, 7376], 7⟩, ⟨⟨2360000000, 2280000000⟩, ⟨2428888888, 2397777772⟩, ⟨2240000000, 2240000000⟩, ⟨2242222222, 2209777790⟩⟩⟩,
  ⟨⟨![5472, 6024, 8545, 9027, 10532], 11⟩, ⟨⟨2260000000, 2260000000⟩, ⟨2415555554, 2393333328⟩, ⟨2240000000, 2240000000⟩, ⟨2248888890, 2242222234⟩⟩⟩,
  ⟨⟨![6864, 7416, 10158, 12294, 13668], 14⟩, ⟨⟨2300000000, 2280000000⟩, ⟨2419999998, 2395555550⟩, ⟨2240000000, 2240000000⟩, ⟨2247777778, 2233777790⟩⟩⟩]

theorem compactSamplesD5Chunk033_component0_pos : compactSamplesD5Chunk033.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk033_component0_neg : compactSamplesD5Chunk033.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk033_component0 : compactSamplesD5Chunk033.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk033_component0_pos compactSamplesD5Chunk033_component0_neg

theorem compactSamplesD5Chunk033_component1_pos : compactSamplesD5Chunk033.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk033_component1_neg : compactSamplesD5Chunk033.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk033_component1 : compactSamplesD5Chunk033.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk033_component1_pos compactSamplesD5Chunk033_component1_neg

theorem compactSamplesD5Chunk033_component2_pos : compactSamplesD5Chunk033.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk033_component2_neg : compactSamplesD5Chunk033.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk033_component2 : compactSamplesD5Chunk033.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk033_component2_pos compactSamplesD5Chunk033_component2_neg

theorem compactSamplesD5Chunk033_component3_pos : compactSamplesD5Chunk033.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk033_component3_neg : compactSamplesD5Chunk033.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk033_component3 : compactSamplesD5Chunk033.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk033_component3_pos compactSamplesD5Chunk033_component3_neg

theorem compactSamplesD5Chunk033_checked : compactSamplesD5Chunk033.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk033_component0 compactSamplesD5Chunk033_component1 compactSamplesD5Chunk033_component2 compactSamplesD5Chunk033_component3

def compactSamplesD5Chunk034 : List (CompactSampleData 5) := [
  ⟨⟨![2364, 2452, 3920, 4096, 5168], 5⟩, ⟨⟨2340000000, 2300000000⟩, ⟨2424444442, 2397777772⟩, ⟨2240000000, 2240000000⟩, ⟨2246666666, 2225333346⟩⟩⟩,
  ⟨⟨![7181, 7752, 10413, 10705, 14349], 14⟩, ⟨⟨2270000000, 2270000000⟩, ⟨2415555556, 2397777772⟩, ⟨2240000000, 2240000000⟩, ⟨2244444446, 2231111120⟩⟩⟩,
  ⟨⟨![9575, 10350, 12985, 15695, 19795], 19⟩, ⟨⟨2310000000, 2290000000⟩, ⟨2420000000, 2399999994⟩, ⟨2240000000, 2240000000⟩, ⟨2243333334, 2222666676⟩⟩⟩]

theorem compactSamplesD5Chunk034_component0_pos : compactSamplesD5Chunk034.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk034_component0_neg : compactSamplesD5Chunk034.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk034_component0 : compactSamplesD5Chunk034.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk034_component0_pos compactSamplesD5Chunk034_component0_neg

theorem compactSamplesD5Chunk034_component1_pos : compactSamplesD5Chunk034.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk034_component1_neg : compactSamplesD5Chunk034.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk034_component1 : compactSamplesD5Chunk034.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk034_component1_pos compactSamplesD5Chunk034_component1_neg

theorem compactSamplesD5Chunk034_component2_pos : compactSamplesD5Chunk034.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk034_component2_neg : compactSamplesD5Chunk034.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk034_component2 : compactSamplesD5Chunk034.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk034_component2_pos compactSamplesD5Chunk034_component2_neg

theorem compactSamplesD5Chunk034_component3_pos : compactSamplesD5Chunk034.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk034_component3_neg : compactSamplesD5Chunk034.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk034_component3 : compactSamplesD5Chunk034.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk034_component3_pos compactSamplesD5Chunk034_component3_neg

theorem compactSamplesD5Chunk034_checked : compactSamplesD5Chunk034.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk034_component0 compactSamplesD5Chunk034_component1 compactSamplesD5Chunk034_component2 compactSamplesD5Chunk034_component3

def compactSamplesD5Chunk035 : List (CompactSampleData 5) := [
  ⟨⟨![4853, 5312, 7460, 7710, 10665], 10⟩, ⟨⟨2350000000, 2310000000⟩, ⟨2424444444, 2402222216⟩, ⟨2240000000, 2240000000⟩, ⟨2242222222, 2214222232⟩⟩⟩,
  ⟨⟨![5339, 5488, 7254, 7416, 10503], 10⟩, ⟨⟨2260000000, 2300000000⟩, ⟨2411111112, 2402222216⟩, ⟨2240000000, 2240000000⟩, ⟨2244444446, 2235555562⟩⟩⟩,
  ⟨⟨![9361, 9742, 11849, 14587, 19261], 18⟩, ⟨⟨2300000000, 2320000000⟩, ⟨2415555556, 2404444438⟩, ⟨2240000000, 2240000000⟩, ⟨2243333334, 2227111118⟩⟩⟩]

theorem compactSamplesD5Chunk035_component0_pos : compactSamplesD5Chunk035.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk035_component0_neg : compactSamplesD5Chunk035.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk035_component0 : compactSamplesD5Chunk035.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk035_component0_pos compactSamplesD5Chunk035_component0_neg

theorem compactSamplesD5Chunk035_component1_pos : compactSamplesD5Chunk035.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk035_component1_neg : compactSamplesD5Chunk035.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk035_component1 : compactSamplesD5Chunk035.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk035_component1_pos compactSamplesD5Chunk035_component1_neg

theorem compactSamplesD5Chunk035_component2_pos : compactSamplesD5Chunk035.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk035_component2_neg : compactSamplesD5Chunk035.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk035_component2 : compactSamplesD5Chunk035.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk035_component2_pos compactSamplesD5Chunk035_component2_neg

theorem compactSamplesD5Chunk035_component3_pos : compactSamplesD5Chunk035.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk035_component3_neg : compactSamplesD5Chunk035.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk035_component3 : compactSamplesD5Chunk035.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk035_component3_pos compactSamplesD5Chunk035_component3_neg

theorem compactSamplesD5Chunk035_checked : compactSamplesD5Chunk035.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk035_component0 compactSamplesD5Chunk035_component1 compactSamplesD5Chunk035_component2 compactSamplesD5Chunk035_component3

def compactSamplesD5Chunk036 : List (CompactSampleData 5) := [
  ⟨⟨![5015, 5312, 7298, 7548, 10827], 10⟩, ⟨⟨2340000000, 2340000000⟩, ⟨2420000000, 2406666660⟩, ⟨2240000000, 2240000000⟩, ⟨2242222222, 2218666674⟩⟩⟩,
  ⟨⟨![4444, 4500, 4796, 7368, 7692], 8⟩, ⟨⟨2340000000, 2240000000⟩, ⟨2426666666, 2391111106⟩, ⟨2240000000, 2240000000⟩, ⟨2242960318, 2200444456⟩⟩⟩,
  ⟨⟨![6624, 6736, 8678, 9554, 11608], 12⟩, ⟨⟨2280000000, 2240000000⟩, ⟨2420000000, 2393333328⟩, ⟨2240000000, 2240000000⟩, ⟨2244444446, 2226666678⟩⟩⟩]

theorem compactSamplesD5Chunk036_component0_pos : compactSamplesD5Chunk036.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk036_component0_neg : compactSamplesD5Chunk036.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk036_component0 : compactSamplesD5Chunk036.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk036_component0_pos compactSamplesD5Chunk036_component0_neg

theorem compactSamplesD5Chunk036_component1_pos : compactSamplesD5Chunk036.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk036_component1_neg : compactSamplesD5Chunk036.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk036_component1 : compactSamplesD5Chunk036.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk036_component1_pos compactSamplesD5Chunk036_component1_neg

theorem compactSamplesD5Chunk036_component2_pos : compactSamplesD5Chunk036.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk036_component2_neg : compactSamplesD5Chunk036.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk036_component2 : compactSamplesD5Chunk036.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk036_component2_pos compactSamplesD5Chunk036_component2_neg

theorem compactSamplesD5Chunk036_component3_pos : compactSamplesD5Chunk036.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk036_component3_neg : compactSamplesD5Chunk036.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk036_component3 : compactSamplesD5Chunk036.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk036_component3_pos compactSamplesD5Chunk036_component3_neg

theorem compactSamplesD5Chunk036_checked : compactSamplesD5Chunk036.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk036_component0 compactSamplesD5Chunk036_component1 compactSamplesD5Chunk036_component2 compactSamplesD5Chunk036_component3

end Goldbach.DS6.Finite
