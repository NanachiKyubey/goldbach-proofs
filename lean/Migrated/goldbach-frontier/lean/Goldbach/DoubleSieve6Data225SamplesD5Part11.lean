import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD5Chunk041 : List (CompactSampleData 5) := [
  ⟨⟨![3934, 4082, 4676, 6830, 9278], 8⟩, ⟨⟨2300000000, 2300000000⟩, ⟨2399999998, 2399999992⟩, ⟨2240000000, 2220000000⟩, ⟨2244444444, 2233777784⟩⟩⟩,
  ⟨⟨![3786, 3934, 4676, 7052, 9352], 8⟩, ⟨⟨2260000000, 2300000000⟩, ⟨2395555554, 2399999992⟩, ⟨2240000000, 2240000000⟩, ⟨2244444444, 2234293656⟩⟩⟩,
  ⟨⟨![3934, 4082, 4676, 6087, 10021], 8⟩, ⟨⟨2340000000, 2320000000⟩, ⟨2402222220, 2402222214⟩, ⟨2240000000, 2220000000⟩, ⟨2244444444, 2227555562⟩⟩⟩]

theorem compactSamplesD5Chunk041_component0_pos : compactSamplesD5Chunk041.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk041_component0_neg : compactSamplesD5Chunk041.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk041_component0 : compactSamplesD5Chunk041.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk041_component0_pos compactSamplesD5Chunk041_component0_neg

theorem compactSamplesD5Chunk041_component1_pos : compactSamplesD5Chunk041.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk041_component1_neg : compactSamplesD5Chunk041.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk041_component1 : compactSamplesD5Chunk041.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk041_component1_pos compactSamplesD5Chunk041_component1_neg

theorem compactSamplesD5Chunk041_component2_pos : compactSamplesD5Chunk041.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk041_component2_neg : compactSamplesD5Chunk041.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk041_component2 : compactSamplesD5Chunk041.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk041_component2_pos compactSamplesD5Chunk041_component2_neg

theorem compactSamplesD5Chunk041_component3_pos : compactSamplesD5Chunk041.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk041_component3_neg : compactSamplesD5Chunk041.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk041_component3 : compactSamplesD5Chunk041.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk041_component3_pos compactSamplesD5Chunk041_component3_neg

theorem compactSamplesD5Chunk041_checked : compactSamplesD5Chunk041.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk041_component0 compactSamplesD5Chunk041_component1 compactSamplesD5Chunk041_component2 compactSamplesD5Chunk041_component3

def compactSamplesD5Chunk042 : List (CompactSampleData 5) := [
  ⟨⟨![3786, 3934, 4676, 6309, 10095], 8⟩, ⟨⟨2300000000, 2320000000⟩, ⟨2397777776, 2402222214⟩, ⟨2240000000, 2240000000⟩, ⟨2244444444, 2228071434⟩⟩⟩,
  ⟨⟨![2431, 2579, 2904, 3591, 6495], 5⟩, ⟨⟨2380000000, 2340000000⟩, ⟨2408888888, 2404444436⟩, ⟨2246666666, 2220000000⟩, ⟨2244444444, 2225777786⟩⟩⟩,
  ⟨⟨![2357, 2505, 2904, 3665, 6569], 5⟩, ⟨⟨2340000000, 2340000000⟩, ⟨2404444444, 2404444436⟩, ⟨2246666666, 2240000000⟩, ⟨2244444444, 2226293658⟩⟩⟩]

theorem compactSamplesD5Chunk042_component0_pos : compactSamplesD5Chunk042.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk042_component0_neg : compactSamplesD5Chunk042.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk042_component0 : compactSamplesD5Chunk042.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk042_component0_pos compactSamplesD5Chunk042_component0_neg

theorem compactSamplesD5Chunk042_component1_pos : compactSamplesD5Chunk042.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk042_component1_neg : compactSamplesD5Chunk042.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk042_component1 : compactSamplesD5Chunk042.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk042_component1_pos compactSamplesD5Chunk042_component1_neg

theorem compactSamplesD5Chunk042_component2_pos : compactSamplesD5Chunk042.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk042_component2_neg : compactSamplesD5Chunk042.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk042_component2 : compactSamplesD5Chunk042.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk042_component2_pos compactSamplesD5Chunk042_component2_neg

theorem compactSamplesD5Chunk042_component3_pos : compactSamplesD5Chunk042.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk042_component3_neg : compactSamplesD5Chunk042.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk042_component3 : compactSamplesD5Chunk042.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk042_component3_pos compactSamplesD5Chunk042_component3_neg

theorem compactSamplesD5Chunk042_checked : compactSamplesD5Chunk042.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk042_component0 compactSamplesD5Chunk042_component1 compactSamplesD5Chunk042_component2 compactSamplesD5Chunk042_component3

def compactSamplesD5Chunk043 : List (CompactSampleData 5) := [
  ⟨⟨![5864, 6476, 7088, 9892, 13880], 12⟩, ⟨⟨2290000000, 2300000000⟩, ⟨2399999998, 2399999992⟩, ⟨2240000000, 2230000000⟩, ⟨2244444444, 2233777784⟩⟩⟩,
  ⟨⟨![4862, 5344, 5956, 7488, 12350], 10⟩, ⟨⟨2330000000, 2320000000⟩, ⟨2402222220, 2402222214⟩, ⟨2240000000, 2230000000⟩, ⟨2244444444, 2227555562⟩⟩⟩,
  ⟨⟨![6277, 7126, 7733, 8893, 16771], 13⟩, ⟨⟨2370000000, 2340000000⟩, ⟨2408888888, 2404444436⟩, ⟨2246666666, 2230000000⟩, ⟨2244444444, 2225777786⟩⟩⟩]

theorem compactSamplesD5Chunk043_component0_pos : compactSamplesD5Chunk043.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk043_component0_neg : compactSamplesD5Chunk043.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk043_component0 : compactSamplesD5Chunk043.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk043_component0_pos compactSamplesD5Chunk043_component0_neg

theorem compactSamplesD5Chunk043_component1_pos : compactSamplesD5Chunk043.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk043_component1_neg : compactSamplesD5Chunk043.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk043_component1 : compactSamplesD5Chunk043.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk043_component1_pos compactSamplesD5Chunk043_component1_neg

theorem compactSamplesD5Chunk043_component2_pos : compactSamplesD5Chunk043.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk043_component2_neg : compactSamplesD5Chunk043.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk043_component2 : compactSamplesD5Chunk043.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk043_component2_pos compactSamplesD5Chunk043_component2_neg

theorem compactSamplesD5Chunk043_component3_pos : compactSamplesD5Chunk043.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk043_component3_neg : compactSamplesD5Chunk043.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk043_component3 : compactSamplesD5Chunk043.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk043_component3_pos compactSamplesD5Chunk043_component3_neg

theorem compactSamplesD5Chunk043_checked : compactSamplesD5Chunk043.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk043_component0 compactSamplesD5Chunk043_component1 compactSamplesD5Chunk043_component2 compactSamplesD5Chunk043_component3

def compactSamplesD5Chunk044 : List (CompactSampleData 5) := [
  ⟨⟨![3934, 4082, 4676, 5270, 10838], 8⟩, ⟨⟨2420000000, 2360000000⟩, ⟨2415555556, 2406666658⟩, ⟨2253333332, 2220000000⟩, ⟨2244444444, 2224000010⟩⟩⟩,
  ⟨⟨![3786, 3934, 4676, 5418, 10986], 8⟩, ⟨⟨2380000000, 2360000000⟩, ⟨2411111112, 2406666658⟩, ⟨2253333332, 2240000000⟩, ⟨2244444444, 2224515882⟩⟩⟩,
  ⟨⟨![6351, 6996, 7659, 8373, 17421], 13⟩, ⟨⟨2410000000, 2360000000⟩, ⟨2415555556, 2406666658⟩, ⟨2253333332, 2230000000⟩, ⟨2244444444, 2224000010⟩⟩⟩]

theorem compactSamplesD5Chunk044_component0_pos : compactSamplesD5Chunk044.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk044_component0_neg : compactSamplesD5Chunk044.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk044_component0 : compactSamplesD5Chunk044.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk044_component0_pos compactSamplesD5Chunk044_component0_neg

theorem compactSamplesD5Chunk044_component1_pos : compactSamplesD5Chunk044.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk044_component1_neg : compactSamplesD5Chunk044.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk044_component1 : compactSamplesD5Chunk044.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk044_component1_pos compactSamplesD5Chunk044_component1_neg

theorem compactSamplesD5Chunk044_component2_pos : compactSamplesD5Chunk044.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk044_component2_neg : compactSamplesD5Chunk044.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk044_component2 : compactSamplesD5Chunk044.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk044_component2_pos compactSamplesD5Chunk044_component2_neg

theorem compactSamplesD5Chunk044_component3_pos : compactSamplesD5Chunk044.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk044_component3_neg : compactSamplesD5Chunk044.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk044_component3 : compactSamplesD5Chunk044.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk044_component3_pos compactSamplesD5Chunk044_component3_neg

theorem compactSamplesD5Chunk044_checked : compactSamplesD5Chunk044.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk044_component0 compactSamplesD5Chunk044_component1 compactSamplesD5Chunk044_component2 compactSamplesD5Chunk044_component3

end Goldbach.DS6.Finite
