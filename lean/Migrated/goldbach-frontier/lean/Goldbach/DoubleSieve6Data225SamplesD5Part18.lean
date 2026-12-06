import Goldbach.DoubleSieve6Data225SamplePoint

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def compactSamplesD5Chunk069 : List (CompactSampleData 5) := [
  ⟨⟨![6776, 7801, 7996, 8386, 15841], 13⟩, ⟨⟨1310000000, 1290000000⟩, ⟨1253333334, 1248888884⟩, ⟨1139999998, 1120000000⟩, ⟨1124444444, 1114666666⟩⟩⟩,
  ⟨⟨![4382, 4596, 4698, 4902, 10222], 8⟩, ⟨⟨1350000000, 1310000000⟩, ⟨1260000002, 1251111106⟩, ⟨1139999998, 1120000000⟩, ⟨1127777778, 1119111112⟩⟩⟩,
  ⟨⟨![2505, 2904, 2941, 4788, 4862], 5⟩, ⟨⟨1290000000, 1190000000⟩, ⟨1253333332, 1231111110⟩, ⟨1126666666, 1120000000⟩, ⟨1127396828, 1103039688⟩⟩⟩]

theorem compactSamplesD5Chunk069_component0_pos : compactSamplesD5Chunk069.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk069_component0_neg : compactSamplesD5Chunk069.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk069_component0 : compactSamplesD5Chunk069.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk069_component0_pos compactSamplesD5Chunk069_component0_neg

theorem compactSamplesD5Chunk069_component1_pos : compactSamplesD5Chunk069.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk069_component1_neg : compactSamplesD5Chunk069.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk069_component1 : compactSamplesD5Chunk069.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk069_component1_pos compactSamplesD5Chunk069_component1_neg

theorem compactSamplesD5Chunk069_component2_pos : compactSamplesD5Chunk069.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk069_component2_neg : compactSamplesD5Chunk069.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk069_component2 : compactSamplesD5Chunk069.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk069_component2_pos compactSamplesD5Chunk069_component2_neg

theorem compactSamplesD5Chunk069_component3_pos : compactSamplesD5Chunk069.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk069_component3_neg : compactSamplesD5Chunk069.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk069_component3 : compactSamplesD5Chunk069.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk069_component3_pos compactSamplesD5Chunk069_component3_neg

theorem compactSamplesD5Chunk069_checked : compactSamplesD5Chunk069.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk069_component0 compactSamplesD5Chunk069_component1 compactSamplesD5Chunk069_component2 compactSamplesD5Chunk069_component3

def compactSamplesD5Chunk070 : List (CompactSampleData 5) := [
  ⟨⟨![2431, 2904, 3015, 4751, 4899], 5⟩, ⟨⟨1270000000, 1210000000⟩, ⟨1251111110, 1231111110⟩, ⟨1126666666, 1120000000⟩, ⟨1127769844, 1103039688⟩⟩⟩,
  ⟨⟨![2357, 2904, 3089, 4788, 4862], 5⟩, ⟨⟨1250000000, 1230000000⟩, ⟨1248888888, 1231111110⟩, ⟨1126666666, 1120000000⟩, ⟨1128142860, 1103039688⟩⟩⟩,
  ⟨⟨![2394, 2904, 2978, 4714, 5010], 5⟩, ⟨⟨1250000000, 1230000000⟩, ⟨1248888888, 1231111110⟩, ⟨1126666666, 1120000000⟩, ⟨1128142860, 1103039688⟩⟩⟩]

theorem compactSamplesD5Chunk070_component0_pos : compactSamplesD5Chunk070.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk070_component0_neg : compactSamplesD5Chunk070.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk070_component0 : compactSamplesD5Chunk070.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk070_component0_pos compactSamplesD5Chunk070_component0_neg

theorem compactSamplesD5Chunk070_component1_pos : compactSamplesD5Chunk070.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk070_component1_neg : compactSamplesD5Chunk070.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk070_component1 : compactSamplesD5Chunk070.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk070_component1_pos compactSamplesD5Chunk070_component1_neg

theorem compactSamplesD5Chunk070_component2_pos : compactSamplesD5Chunk070.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk070_component2_neg : compactSamplesD5Chunk070.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk070_component2 : compactSamplesD5Chunk070.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk070_component2_pos compactSamplesD5Chunk070_component2_neg

theorem compactSamplesD5Chunk070_component3_pos : compactSamplesD5Chunk070.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk070_component3_neg : compactSamplesD5Chunk070.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk070_component3 : compactSamplesD5Chunk070.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk070_component3_pos compactSamplesD5Chunk070_component3_neg

theorem compactSamplesD5Chunk070_checked : compactSamplesD5Chunk070.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk070_component0 compactSamplesD5Chunk070_component1 compactSamplesD5Chunk070_component2 compactSamplesD5Chunk070_component3

def compactSamplesD5Chunk071 : List (CompactSampleData 5) := [
  ⟨⟨![2579, 2904, 3015, 4714, 4788], 5⟩, ⟨⟨1290000000, 1190000000⟩, ⟨1253333332, 1231111110⟩, ⟨1126666666, 1120000000⟩, ⟨1127396828, 1103039688⟩⟩⟩,
  ⟨⟨![2505, 2904, 3089, 4677, 4825], 5⟩, ⟨⟨1270000000, 1210000000⟩, ⟨1251111110, 1231111110⟩, ⟨1126666666, 1120000000⟩, ⟨1127769844, 1103039688⟩⟩⟩,
  ⟨⟨![2895, 3470, 3877, 5642, 5716], 6⟩, ⟨⟨1250000000, 1230000000⟩, ⟨1248888888, 1231111110⟩, ⟨1126666666, 1120000000⟩, ⟨1128142860, 1103039688⟩⟩⟩]

theorem compactSamplesD5Chunk071_component0_pos : compactSamplesD5Chunk071.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk071_component0_neg : compactSamplesD5Chunk071.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk071_component0 : compactSamplesD5Chunk071.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk071_component0_pos compactSamplesD5Chunk071_component0_neg

theorem compactSamplesD5Chunk071_component1_pos : compactSamplesD5Chunk071.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk071_component1_neg : compactSamplesD5Chunk071.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk071_component1 : compactSamplesD5Chunk071.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk071_component1_pos compactSamplesD5Chunk071_component1_neg

theorem compactSamplesD5Chunk071_component2_pos : compactSamplesD5Chunk071.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk071_component2_neg : compactSamplesD5Chunk071.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk071_component2 : compactSamplesD5Chunk071.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk071_component2_pos compactSamplesD5Chunk071_component2_neg

theorem compactSamplesD5Chunk071_component3_pos : compactSamplesD5Chunk071.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk071_component3_neg : compactSamplesD5Chunk071.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk071_component3 : compactSamplesD5Chunk071.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk071_component3_pos compactSamplesD5Chunk071_component3_neg

theorem compactSamplesD5Chunk071_checked : compactSamplesD5Chunk071.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk071_component0 compactSamplesD5Chunk071_component1 compactSamplesD5Chunk071_component2 compactSamplesD5Chunk071_component3

def compactSamplesD5Chunk072 : List (CompactSampleData 5) := [
  ⟨⟨![4342, 4625, 4745, 7484, 7604], 8⟩, ⟨⟨1290000000, 1190000000⟩, ⟨1253333332, 1231111110⟩, ⟨1126666666, 1120000000⟩, ⟨1127396828, 1103039688⟩⟩⟩,
  ⟨⟨![8238, 9073, 9335, 9706, 10448], 13⟩, ⟨⟨220000000, 100000000⟩, ⟨131111120, 77777780⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![11636, 12290, 12760, 15235, 16479], 19⟩, ⟨⟨200000000, 120000000⟩, ⟨126666674, 82222224⟩, ⟨0, 0⟩, ⟨4444444, 0⟩⟩⟩]

theorem compactSamplesD5Chunk072_component0_pos : compactSamplesD5Chunk072.all (·.checkComponentLane 0 true) = true := by decide +kernel

theorem compactSamplesD5Chunk072_component0_neg : compactSamplesD5Chunk072.all (·.checkComponentLane 0 false) = true := by decide +kernel

theorem compactSamplesD5Chunk072_component0 : compactSamplesD5Chunk072.all (·.checkComponent 0) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk072_component0_pos compactSamplesD5Chunk072_component0_neg

theorem compactSamplesD5Chunk072_component1_pos : compactSamplesD5Chunk072.all (·.checkComponentLane 1 true) = true := by decide +kernel

theorem compactSamplesD5Chunk072_component1_neg : compactSamplesD5Chunk072.all (·.checkComponentLane 1 false) = true := by decide +kernel

theorem compactSamplesD5Chunk072_component1 : compactSamplesD5Chunk072.all (·.checkComponent 1) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk072_component1_pos compactSamplesD5Chunk072_component1_neg

theorem compactSamplesD5Chunk072_component2_pos : compactSamplesD5Chunk072.all (·.checkComponentLane 2 true) = true := by decide +kernel

theorem compactSamplesD5Chunk072_component2_neg : compactSamplesD5Chunk072.all (·.checkComponentLane 2 false) = true := by decide +kernel

theorem compactSamplesD5Chunk072_component2 : compactSamplesD5Chunk072.all (·.checkComponent 2) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk072_component2_pos compactSamplesD5Chunk072_component2_neg

theorem compactSamplesD5Chunk072_component3_pos : compactSamplesD5Chunk072.all (·.checkComponentLane 3 true) = true := by decide +kernel

theorem compactSamplesD5Chunk072_component3_neg : compactSamplesD5Chunk072.all (·.checkComponentLane 3 false) = true := by decide +kernel

theorem compactSamplesD5Chunk072_component3 : compactSamplesD5Chunk072.all (·.checkComponent 3) = true :=
  compactComponentChecks_of_lanes compactSamplesD5Chunk072_component3_pos compactSamplesD5Chunk072_component3_neg

theorem compactSamplesD5Chunk072_checked : compactSamplesD5Chunk072.all CompactSampleData.check = true :=
  compactSampleChecks_of_components compactSamplesD5Chunk072_component0 compactSamplesD5Chunk072_component1 compactSamplesD5Chunk072_component2 compactSamplesD5Chunk072_component3

end Goldbach.DS6.Finite
