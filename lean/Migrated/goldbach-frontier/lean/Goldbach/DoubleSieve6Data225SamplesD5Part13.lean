import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD5Chunk049 : List (CompactSampleData 5) := [
  ⟨⟨![2394, 2468, 2904, 4899, 5335], 5⟩, ⟨⟨2300000000, 2260000000⟩, ⟨2402222222, 2386666662⟩, ⟨2240000000, 2240000000⟩, ⟨2246293652, 2223182554⟩⟩⟩,
  ⟨⟨![5433, 5627, 6420, 10944, 11176], 11⟩, ⟨⟨2320000000, 2280000000⟩, ⟨2404444444, 2386666662⟩, ⟨2240000000, 2220000000⟩, ⟨2246666668, 2236373032⟩⟩⟩,
  ⟨⟨![3786, 3934, 4676, 8035, 8369], 8⟩, ⟨⟨2280000000, 2280000000⟩, ⟨2400000000, 2386666662⟩, ⟨2240000000, 2240000000⟩, ⟨2246666668, 2238738110⟩⟩⟩]

theorem compactSamplesD5Chunk049_component0_pos : compactSamplesD5Chunk049.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk049_component0_neg : compactSamplesD5Chunk049.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk049_component0 : compactSamplesD5Chunk049.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk049_component0_pos compactSamplesD5Chunk049_component0_neg

theorem compactSamplesD5Chunk049_component1_pos : compactSamplesD5Chunk049.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk049_component1_neg : compactSamplesD5Chunk049.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk049_component1 : compactSamplesD5Chunk049.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk049_component1_pos compactSamplesD5Chunk049_component1_neg

theorem compactSamplesD5Chunk049_component2_pos : compactSamplesD5Chunk049.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk049_component2_neg : compactSamplesD5Chunk049.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk049_component2 : compactSamplesD5Chunk049.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk049_component2_pos compactSamplesD5Chunk049_component2_neg

theorem compactSamplesD5Chunk049_component3_pos : compactSamplesD5Chunk049.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk049_component3_neg : compactSamplesD5Chunk049.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk049_component3 : compactSamplesD5Chunk049.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk049_component3_pos compactSamplesD5Chunk049_component3_neg

theorem compactSamplesD5Chunk049_checked : compactSamplesD5Chunk049.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk049_component0 compactSamplesD5Chunk049_component1 compactSamplesD5Chunk049_component2 compactSamplesD5Chunk049_component3

def compactSamplesD5Chunk050 : List (CompactSampleData 5) := [
  ⟨⟨![2431, 2579, 2904, 4751, 5335], 5⟩, ⟨⟨2330000000, 2290000000⟩, ⟨2402222222, 2386666662⟩, ⟨2240000000, 2220000000⟩, ⟨2246293652, 2216373030⟩⟩⟩,
  ⟨⟨![2357, 2505, 2904, 4825, 5409], 5⟩, ⟨⟨2290000000, 2290000000⟩, ⟨2397777778, 2386666662⟩, ⟨2240000000, 2240000000⟩, ⟨2246293652, 2218738108⟩⟩⟩,
  ⟨⟨![5177, 5446, 5743, 9757, 9877], 10⟩, ⟨⟨2350000000, 2240000000⟩, ⟨2408888888, 2386666662⟩, ⟨2240000000, 2230000000⟩, ⟨2245920636, 2205261920⟩⟩⟩]

theorem compactSamplesD5Chunk050_component0_pos : compactSamplesD5Chunk050.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk050_component0_neg : compactSamplesD5Chunk050.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk050_component0 : compactSamplesD5Chunk050.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk050_component0_pos compactSamplesD5Chunk050_component0_neg

theorem compactSamplesD5Chunk050_component1_pos : compactSamplesD5Chunk050.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk050_component1_neg : compactSamplesD5Chunk050.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk050_component1 : compactSamplesD5Chunk050.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk050_component1_pos compactSamplesD5Chunk050_component1_neg

theorem compactSamplesD5Chunk050_component2_pos : compactSamplesD5Chunk050.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk050_component2_neg : compactSamplesD5Chunk050.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk050_component2 : compactSamplesD5Chunk050.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk050_component2_pos compactSamplesD5Chunk050_component2_neg

theorem compactSamplesD5Chunk050_component3_pos : compactSamplesD5Chunk050.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk050_component3_neg : compactSamplesD5Chunk050.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk050_component3 : compactSamplesD5Chunk050.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk050_component3_pos compactSamplesD5Chunk050_component3_neg

theorem compactSamplesD5Chunk050_checked : compactSamplesD5Chunk050.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk050_component0 compactSamplesD5Chunk050_component1 compactSamplesD5Chunk050_component2 compactSamplesD5Chunk050_component3

def compactSamplesD5Chunk051 : List (CompactSampleData 5) := [
  ⟨⟨![6031, 6448, 7023, 11599, 12099], 12⟩, ⟨⟨2330000000, 2260000000⟩, ⟨2406666666, 2386666662⟩, ⟨2240000000, 2230000000⟩, ⟨2246293652, 2220817476⟩⟩⟩,
  ⟨⟨![5809, 6374, 7171, 11784, 12062], 12⟩, ⟨⟨2310000000, 2280000000⟩, ⟨2404444444, 2386666662⟩, ⟨2240000000, 2230000000⟩, ⟨2246666668, 2236373032⟩⟩⟩,
  ⟨⟨![3860, 4342, 4676, 7572, 8350], 8⟩, ⟨⟨2320000000, 2290000000⟩, ⟨2402222222, 2386666662⟩, ⟨2240000000, 2230000000⟩, ⟨2246293652, 2216373030⟩⟩⟩]

theorem compactSamplesD5Chunk051_component0_pos : compactSamplesD5Chunk051.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk051_component0_neg : compactSamplesD5Chunk051.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk051_component0 : compactSamplesD5Chunk051.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk051_component0_pos compactSamplesD5Chunk051_component0_neg

theorem compactSamplesD5Chunk051_component1_pos : compactSamplesD5Chunk051.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk051_component1_neg : compactSamplesD5Chunk051.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk051_component1 : compactSamplesD5Chunk051.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk051_component1_pos compactSamplesD5Chunk051_component1_neg

theorem compactSamplesD5Chunk051_component2_pos : compactSamplesD5Chunk051.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk051_component2_neg : compactSamplesD5Chunk051.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk051_component2 : compactSamplesD5Chunk051.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk051_component2_pos compactSamplesD5Chunk051_component2_neg

theorem compactSamplesD5Chunk051_component3_pos : compactSamplesD5Chunk051.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk051_component3_neg : compactSamplesD5Chunk051.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk051_component3 : compactSamplesD5Chunk051.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk051_component3_pos compactSamplesD5Chunk051_component3_neg

theorem compactSamplesD5Chunk051_checked : compactSamplesD5Chunk051.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk051_component0 compactSamplesD5Chunk051_component1 compactSamplesD5Chunk051_component2 compactSamplesD5Chunk051_component3

def compactSamplesD5Chunk052 : List (CompactSampleData 5) := [
  ⟨⟨![2468, 2542, 2904, 4677, 5409], 5⟩, ⟨⟨2320000000, 2320000000⟩, ⟨2397777778, 2386666662⟩, ⟨2240000000, 2220000000⟩, ⟨2246293652, 2211928584⟩⟩⟩,
  ⟨⟨![2394, 2468, 2904, 4751, 5483], 5⟩, ⟨⟨2280000000, 2320000000⟩, ⟨2393333334, 2386666662⟩, ⟨2240000000, 2240000000⟩, ⟨2246293652, 2214293662⟩⟩⟩,
  ⟨⟨![6415, 6564, 7023, 11502, 11696], 12⟩, ⟨⟨2340000000, 2240000000⟩, ⟨2408888888, 2386666662⟩, ⟨2240000000, 2240000000⟩, ⟨2245920636, 2205261920⟩⟩⟩]

theorem compactSamplesD5Chunk052_component0_pos : compactSamplesD5Chunk052.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk052_component0_neg : compactSamplesD5Chunk052.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk052_component0 : compactSamplesD5Chunk052.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk052_component0_pos compactSamplesD5Chunk052_component0_neg

theorem compactSamplesD5Chunk052_component1_pos : compactSamplesD5Chunk052.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk052_component1_neg : compactSamplesD5Chunk052.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk052_component1 : compactSamplesD5Chunk052.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk052_component1_pos compactSamplesD5Chunk052_component1_neg

theorem compactSamplesD5Chunk052_component2_pos : compactSamplesD5Chunk052.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk052_component2_neg : compactSamplesD5Chunk052.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk052_component2 : compactSamplesD5Chunk052.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk052_component2_pos compactSamplesD5Chunk052_component2_neg

theorem compactSamplesD5Chunk052_component3_pos : compactSamplesD5Chunk052.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk052_component3_neg : compactSamplesD5Chunk052.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk052_component3 : compactSamplesD5Chunk052.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk052_component3_pos compactSamplesD5Chunk052_component3_neg

theorem compactSamplesD5Chunk052_checked : compactSamplesD5Chunk052.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk052_component0 compactSamplesD5Chunk052_component1 compactSamplesD5Chunk052_component2 compactSamplesD5Chunk052_component3

end Goldbach.DS6.Finite
