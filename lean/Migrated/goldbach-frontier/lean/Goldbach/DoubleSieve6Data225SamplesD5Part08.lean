import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD5Chunk029 : List (CompactSampleData 5) := [
  ⟨⟨![9464, 10188, 15363, 16383, 17002], 19⟩, ⟨⟨2260000000, 2260000000⟩, ⟨2428888886, 2402222216⟩, ⟨2240000000, 2240000000⟩, ⟨2253333332, 2240000008⟩⟩⟩,
  ⟨⟨![6054, 6444, 8878, 10800, 11024], 12⟩, ⟨⟨2300000000, 2280000000⟩, ⟨2431111108, 2404444438⟩, ⟨2240000000, 2240000000⟩, ⟨2253333332, 2229333342⟩⟩⟩,
  ⟨⟨![2788, 2816, 3200, 4584, 4612], 5⟩, ⟨⟨2340000000, 2240000000⟩, ⟨2440000000, 2395555550⟩, ⟨2240000000, 2240000000⟩, ⟨2244444444, 2193777786⟩⟩⟩]

theorem compactSamplesD5Chunk029_component0_pos : compactSamplesD5Chunk029.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk029_component0_neg : compactSamplesD5Chunk029.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk029_component0 : compactSamplesD5Chunk029.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk029_component0_pos compactSamplesD5Chunk029_component0_neg

theorem compactSamplesD5Chunk029_component1_pos : compactSamplesD5Chunk029.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk029_component1_neg : compactSamplesD5Chunk029.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk029_component1 : compactSamplesD5Chunk029.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk029_component1_pos compactSamplesD5Chunk029_component1_neg

theorem compactSamplesD5Chunk029_component2_pos : compactSamplesD5Chunk029.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk029_component2_neg : compactSamplesD5Chunk029.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk029_component2 : compactSamplesD5Chunk029.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk029_component2_pos compactSamplesD5Chunk029_component2_neg

theorem compactSamplesD5Chunk029_component3_pos : compactSamplesD5Chunk029.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk029_component3_neg : compactSamplesD5Chunk029.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk029_component3 : compactSamplesD5Chunk029.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk029_component3_pos compactSamplesD5Chunk029_component3_neg

theorem compactSamplesD5Chunk029_checked : compactSamplesD5Chunk029.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk029_component0 compactSamplesD5Chunk029_component1 compactSamplesD5Chunk029_component2 compactSamplesD5Chunk029_component3

def compactSamplesD5Chunk030 : List (CompactSampleData 5) := [
  ⟨⟨![4444, 4500, 5850, 6638, 7368], 8⟩, ⟨⟨2280000000, 2240000000⟩, ⟨2433333332, 2397777772⟩, ⟨2240000000, 2240000000⟩, ⟨2248888888, 2222222230⟩⟩⟩,
  ⟨⟨![3878, 3934, 4648, 6272, 6468], 7⟩, ⟨⟨2320000000, 2260000000⟩, ⟨2435555554, 2399999994⟩, ⟨2240000000, 2240000000⟩, ⟨2248888888, 2211555564⟩⟩⟩,
  ⟨⟨![7190, 7302, 9936, 10928, 11444], 13⟩, ⟨⟨2260000000, 2260000000⟩, ⟨2428888886, 2402222216⟩, ⟨2240000000, 2240000000⟩, ⟨2253333332, 2240000008⟩⟩⟩]

theorem compactSamplesD5Chunk030_component0_pos : compactSamplesD5Chunk030.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk030_component0_neg : compactSamplesD5Chunk030.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk030_component0 : compactSamplesD5Chunk030.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk030_component0_pos compactSamplesD5Chunk030_component0_neg

theorem compactSamplesD5Chunk030_component1_pos : compactSamplesD5Chunk030.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk030_component1_neg : compactSamplesD5Chunk030.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk030_component1 : compactSamplesD5Chunk030.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk030_component1_pos compactSamplesD5Chunk030_component1_neg

theorem compactSamplesD5Chunk030_component2_pos : compactSamplesD5Chunk030.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk030_component2_neg : compactSamplesD5Chunk030.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk030_component2 : compactSamplesD5Chunk030.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk030_component2_pos compactSamplesD5Chunk030_component2_neg

theorem compactSamplesD5Chunk030_component3_pos : compactSamplesD5Chunk030.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk030_component3_neg : compactSamplesD5Chunk030.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk030_component3 : compactSamplesD5Chunk030.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk030_component3_pos compactSamplesD5Chunk030_component3_neg

theorem compactSamplesD5Chunk030_checked : compactSamplesD5Chunk030.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk030_component0 compactSamplesD5Chunk030_component1 compactSamplesD5Chunk030_component2 compactSamplesD5Chunk030_component3

def compactSamplesD5Chunk031 : List (CompactSampleData 5) := [
  ⟨⟨![3836, 3920, 4732, 6300, 6412], 7⟩, ⟨⟨2300000000, 2280000000⟩, ⟨2431111108, 2404444438⟩, ⟨2240000000, 2240000000⟩, ⟨2253333332, 2229333342⟩⟩⟩,
  ⟨⟨![4398, 4936, 5316, 8194, 9556], 9⟩, ⟨⟨2320000000, 2290000000⟩, ⟨2420000000, 2399999994⟩, ⟨2240000000, 2230000000⟩, ⟨2243333334, 2222666676⟩⟩⟩,
  ⟨⟨![2505, 2579, 2904, 4566, 5446], 5⟩, ⟨⟨2320000000, 2320000000⟩, ⟨2415555556, 2404444438⟩, ⟨2240000000, 2220000000⟩, ⟨2243333334, 2227111118⟩⟩⟩]

theorem compactSamplesD5Chunk031_component0_pos : compactSamplesD5Chunk031.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk031_component0_neg : compactSamplesD5Chunk031.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk031_component0 : compactSamplesD5Chunk031.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk031_component0_pos compactSamplesD5Chunk031_component0_neg

theorem compactSamplesD5Chunk031_component1_pos : compactSamplesD5Chunk031.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk031_component1_neg : compactSamplesD5Chunk031.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk031_component1 : compactSamplesD5Chunk031.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk031_component1_pos compactSamplesD5Chunk031_component1_neg

theorem compactSamplesD5Chunk031_component2_pos : compactSamplesD5Chunk031.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk031_component2_neg : compactSamplesD5Chunk031.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk031_component2 : compactSamplesD5Chunk031.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk031_component2_pos compactSamplesD5Chunk031_component2_neg

theorem compactSamplesD5Chunk031_component3_pos : compactSamplesD5Chunk031.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk031_component3_neg : compactSamplesD5Chunk031.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk031_component3 : compactSamplesD5Chunk031.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk031_component3_pos compactSamplesD5Chunk031_component3_neg

theorem compactSamplesD5Chunk031_checked : compactSamplesD5Chunk031.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk031_component0 compactSamplesD5Chunk031_component1 compactSamplesD5Chunk031_component2 compactSamplesD5Chunk031_component3

def compactSamplesD5Chunk032 : List (CompactSampleData 5) := [
  ⟨⟨![4008, 4342, 4676, 7090, 8684], 8⟩, ⟨⟨2310000000, 2320000000⟩, ⟨2415555556, 2404444438⟩, ⟨2240000000, 2230000000⟩, ⟨2243333334, 2227111118⟩⟩⟩,
  ⟨⟨![7828, 8232, 11225, 11795, 14920], 15⟩, ⟨⟨2280000000, 2240000000⟩, ⟨2420000000, 2393333328⟩, ⟨2240000000, 2240000000⟩, ⟨2244444446, 2226666678⟩⟩⟩,
  ⟨⟨![9846, 10250, 12906, 16238, 19160], 19⟩, ⟨⟨2320000000, 2260000000⟩, ⟨2424444444, 2395555550⟩, ⟨2240000000, 2240000000⟩, ⟨2243333334, 2218222234⟩⟩⟩]

theorem compactSamplesD5Chunk032_component0_pos : compactSamplesD5Chunk032.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk032_component0_neg : compactSamplesD5Chunk032.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk032_component0 : compactSamplesD5Chunk032.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk032_component0_pos compactSamplesD5Chunk032_component0_neg

theorem compactSamplesD5Chunk032_component1_pos : compactSamplesD5Chunk032.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk032_component1_neg : compactSamplesD5Chunk032.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk032_component1 : compactSamplesD5Chunk032.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk032_component1_pos compactSamplesD5Chunk032_component1_neg

theorem compactSamplesD5Chunk032_component2_pos : compactSamplesD5Chunk032.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk032_component2_neg : compactSamplesD5Chunk032.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk032_component2 : compactSamplesD5Chunk032.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk032_component2_pos compactSamplesD5Chunk032_component2_neg

theorem compactSamplesD5Chunk032_component3_pos : compactSamplesD5Chunk032.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk032_component3_neg : compactSamplesD5Chunk032.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk032_component3 : compactSamplesD5Chunk032.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk032_component3_pos compactSamplesD5Chunk032_component3_neg

theorem compactSamplesD5Chunk032_checked : compactSamplesD5Chunk032.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk032_component0 compactSamplesD5Chunk032_component1 compactSamplesD5Chunk032_component2 compactSamplesD5Chunk032_component3

end Goldbach.DS6.Finite
